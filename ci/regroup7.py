from pathlib import Path
import re,sys,os
def compact(t):
    out=[]
    bodies=[]
    def dump():
        if bodies:
            out.append('#book_data "\n'+'\n'.join(bodies)+'\n"')
            bodies.clear()
    for line in t.splitlines():
        if line.startswith("noncomputable def "):
            name,term=line.split(' : Book := ')
            n=name.split()[2]
            term=term.replace('(.fork ','F ').replace('(.leaf ','L ').replace(')','')
            row=n+' '+re.sub(r'0x[0-9a-f]+',lambda x:str(int(x[0],16)), term)
            assert all(x in ['F','L'] or x.isnumeric() or re.fullmatch(r'(SevenBatchv\d+_|s)\d+',x) for x in row.split()[1:])
            bodies.append(row)
        else:
            dump();out.append(line)
    dump()
    return 'import BookNotation\n'+'\n'.join(out)+'\n'

NL,NC,MAX=10,5,731
def ceil(a,b):return (a+b-1)//b
def block(root,target,k,g):
    c=NL if k=='L' else NC
    first=1+(g-1)*c
    ns='namespace FiveSeven\n'
    code=[]
    for j in range(first,min(g*c,MAX)+1):
        a=(root/f'SevenBatch{k}{j}.lean').read_text(encoding="utf-8")
        if k=='L':a=compact(a)
        h,body=a.split(ns)
        if j==first:
            if k=='L':
                source=h.replace('import SevenBatchL'+str(first-1)+'\n','import SevenBatchL'+str(g-1)+'\n')
                assert 'import BookNotation\n'in source
            else:
                source=h.replace('import SevenBatchL'+str(first)+'\n','import SevenBatchL'+str(ceil(first,NL))+'\n')
            code.append(source+ns)
        content,rest=body.split('end FiveSeven')
        assert not rest.strip()
        code.append(content)
    code.append('end FiveSeven\n')
    (target/f'SevenBatch{k}{g}.lean').write_text(''.join(code),encoding='utf-8')
def basic_groups(root,target):
    for k,c in [('L',NL),('C',NC)]:
        for i in range(1,ceil(MAX,c)+1):block(root,target,k,i)
    for i in range(32):
        name=f'SevenBatchZ{i}.lean'
        a=(root/name).read_text(encoding='utf-8')
        (target/name).write_text(a.replace('import SevenBatchL731\n',f'import SevenBatchL{ceil(MAX,NL)}\n'),encoding='utf-8')
    for f in root.glob('SevenInit*.lean'):
        (target/f.name).write_bytes(f.read_bytes())
def first_main(s):
    return s.replace(''.join(f'import SevenBatchC{j}\n' for j in range(1,MAX+1)),''.join(f'import SevenBatchC{j}\n' for j in range(1,ceil(MAX,NC)+1)))

# Consolidate repeated imports of the same ledger without changing any declarations.
# Keep the size of the early ledgers small, since they store many tree nodes.
LIMIT = {'C':147,'L':74,'Z':31}
FIRST = {'C':83,'L':42,'Z':0}
BUNCH = {'C':8,'L':8,'Z':8}

def part(name,i):
    a=FIRST[name]
    return i if i<a else a+(i-a)//BUNCH[name]

def bundle(src,out):
    import shutil
    for f in sorted(src.glob('SevenInit*.lean')):
        shutil.copyfile(f,out/f.name)
    for k in ('L','C','Z'):
        first=0 if k=='Z' else 1
        groups={}
        for i in range(first,LIMIT[k]+1):
            groups.setdefault(part(k,i),[]).append(i)
        for g,ids in groups.items():
            dest=out/f'SevenBatch{k}{g}.lean'
            if g<FIRST[k]:
                shutil.copyfile(src/dest.name,dest)
                continue
            code=[]
            ns='namespace FiveSeven\n'
            for i in ids:
                u=(src/f'SevenBatch{k}{i}.lean').read_text(encoding="utf-8")
                head,body=u.split(ns)
                if i==ids[0]:
                    dep=part('L',i-1 if k=='L' else LIMIT['L'] if k=='Z' else ceil(ids[-1],2))
                    head,n=re.subn(r'(?m)^import SevenBatchL\d+$','import SevenBatchL'+str(dep),head)
                    assert n==1
                    code.append(head+ns)
                body,tail=body.split('end FiveSeven')
                assert not tail.strip()
                code.append(body)
            code.append('end FiveSeven\n')
            dest.write_text(''.join(code),encoding='utf-8')

def fixmain(s):
    s=first_main(s)
    for k in ('C','Z'):
        first=0 if k=='Z' else 1
        imports=lambda end:''.join(f'import SevenBatch{k}{j}\n' for j in range(first,end+1))
        assert imports(LIMIT[k]) in s
        s=s.replace(imports(LIMIT[k]),imports(part(k,LIMIT[k])))
    return s

def regroup(root,target):
    import tempfile
    with tempfile.TemporaryDirectory() as d:
        src=Path(d)
        basic_groups(root,src)
        bundle(src,target)

if __name__=='__main__':
    regroup(Path(sys.argv[1]),Path(sys.argv[2]))
