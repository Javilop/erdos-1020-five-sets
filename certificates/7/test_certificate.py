"""Independent integer replays and negative controls. Python 3.11+ and C++17."""
from pathlib import Path
import tempfile, gzip, os, sys, shutil, subprocess as sp, shlex
home=Path(__file__).resolve().parent
cert=home/'path_5_7.txt.gz'

def cc(exe):
    opts=shlex.split(os.environ.get('CXX','c++')) + ['-O3','-Wall','-Wextra','-std=c++17']
    if sys.platform=='darwin' and shutil.which("xcrun"):
        cd=Path(sp.check_output(["xcrun","--show-sdk-path"],text=True).strip())/"usr/include/c++/v1"
        if (cd/"iostream").is_file():opts+=['-isystem',str(cd)]
    sp.run(opts+shlex.split(os.environ.get('CXXFLAGS',''))+[str(home/'blocks.cpp'),'-o',str(exe)],check=True)

def bad_versions(z):
    header,r1,r2,z3=z.split(b'\n',3)
    def line(ch):return b' '.join(str(t).encode() for t in ch)+b'\n'
    w,rep,i,j=map(int,r1.split())
    yield 'missing saturated inequality',header+b'\n'+r2+b'\n'+z3
    yield 'different coefficient',header+b'\n'+line([w+1,rep,i,j])+r2+b'\n'+z3
    yield 'exaggerated margin',line([5,7,int(header.split()[2]),100000000000000])+z.partition(b'\n')[2]
    yield 'unknown ID',header+b'\n'+line([w,rep,i,324632])+r2+b'\n'+z3
    yield 'forbidden repeats',header+b'\n'+line([w,1,0,46376,46376,46376,46376,46376,46376])+r2+b'\n'+z3
    yield 'negative weight',header+b'\n'+line([-w,rep,i,j])+r2+b'\n'+z3
    yield 'reversed inclusion',header+b'\n'+line([w,0,0,1])+r2+b'\n'+z3
    yield 'zero scale',line([5,7,0,0])+z.partition(b'\n')[2]

def main():
    if not __debug__ or os.environ.get('PYTHONOPTIMIZE'): raise SystemExit('Use ordinary Python mode.')
    with tempfile.TemporaryDirectory(prefix='five-seven-') as d:
        d=Path(d)
        exe=d/'blocks'
        cc(exe)
        z=gzip.decompress(cert.read_bytes())
        def check(name,data,valid):
            gz=d/'candidate.txt.gz'
            gz.write_bytes(gzip.compress(data,compresslevel=1))
            py=sp.run([sys.executable,'-B',str(home/'verify_path.py'),str(gz)],capture_output=True)
            cp=sp.run([str(exe)],input=data,capture_output=True)
            if valid:
                for r in (py,cp):
                    if r.returncode:raise ValueError(r.stderr.decode()[-900:])
                    print(r.stdout.decode().strip(),flush=True)
            else:
                if not (py.returncode==1 and cp.returncode==1 and
                        b'ValueError: invalid certificate' in py.stderr and b'invalid at line' in cp.stderr):
                    raise ValueError(f'{name} unexpected check results {py} {cp}')
                print('Rejected by both verifiers:',name,flush=True)
        check('original',z,True)
        # Replace one weighted inequality by two equal inequalities of the same total weight.
        print("Positive control, split the first weight:", flush=True)
        header,r1,rest=z.split(b'\n',2)
        w,tail=r1.split(b' ',1)
        if int(w)<2:raise ValueError('first row too small')
        check('valid equivalent certificate',b'\n'.join([header,b'1 '+tail,str(int(w)-1).encode()+b' '+tail,rest]),True)
        for name,version in bad_versions(z):
            check(name,version,False)
        print('All checks passed.')
if __name__=='__main__':main()
