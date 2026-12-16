"""Expand a compact arbitrary-precision certificate to its Lean data modules.

The Lean rules recheck all generated values. This script has no authority
over the kernel. A separate manifest fixes every generated source file.
"""
from pathlib import Path
from itertools import combinations as C
from gzip import open as gzopen
from fractions import Fraction
from math import comb
import bisect
import sys

K=int(sys.argv[1])
root=Path(sys.argv[2])
certificate=Path(sys.argv[3])
if K not in (5,6,7) or not __debug__:
    raise ValueError('Run in standard Python mode with k = 5, 6 or 7.')
cap=5*K-1
d=cap-K+1
namespace={5:'Five',6:'FiveSix',7:'FiveSeven'}[K]
bits=7 if K==7 else 6
base=1<<bits
mark={5:'',6:'Six',7:'Seven'}[K]
prefix=mark+'Batch'
wide='Wide' if bits==7 else ''
lean_namespace=wide or 'Packed'
depth=K
mid={5:(8,11,13),6:(9,12,15),7:(10,13,16)}[K]
low=1<<depth
ratio=Fraction(comb(d,5),comb(cap,4)-comb(d,4))
def header(deps):
    return ''.join(f'import {s}\n' for s in deps)+f"""open Finset Nat TwoLevels TwoLevels.{lean_namespace}
set_option maxHeartbeats 0
set_option maxRecDepth 90000
set_option Elab.async false
set_option exponentiation.threshold 16384

namespace {namespace}
"""
def emit(name,data):
    f=root/(name+'.lean')
    data+=f"\nend {namespace}\n"
    if f.exists():raise FileExistsError(f)
    f.write_bytes(data.encode('utf-8'))

pix=list(C(range(cap),4))+list(C(range(cap),5))
def word(s):return sum(((base**cap-base**z)//(base-1))for z in s)
codes=[word(s)for s in pix]
order=sorted(range(len(pix)),key=codes.__getitem__)
assert len(order)==len(set(codes))==comb(cap+1,5)
address=[0]*len(order)
paths={}
def index(lo=0,hi=len(order),dep=0,p=0,seq=1):
    paths[seq]=(lo,hi,p,dep)
    if hi==lo+1:
        address[order[lo]]=p
        return
    m=(lo+hi)//2
    index(lo,m,dep+1,p,seq*2)
    index(m,hi,dep+1,p+(1<<dep),seq*2+1)
index()
def children(seq):return 2*seq,2*seq+1
def grid():
    def work(seq,s):
        l,h,p,d=paths[seq]
        if h==l+1:return f'(.leaf 0x{codes[order[l]]:x} 0 0)'
        a,b=children(seq)
        if d<depth:
            x,y=work(a,[]),work(b,[])
            s=[header([f'{mark}Init{a}',f'{mark}Init{b}'])]
        else:
            if d==depth:s.append(header(['Seed' if K==5 else wide+'Swift']))
            x,y=work(a,s),work(b,s)
        e=f'(.fork {x} {y})'
        if d<=depth or d in mid:
            s.append(f'noncomputable def s{seq} : Book := {e}\n')
            if d==depth:
                proof='by kernel_rfl' if K==5 else 'Book.from_swift (by decide) (by decide) (by kernel_rfl)'
                s.append(f'theorem good{seq} : s{seq}.ready {cap} 4 = true := {proof}\n')
            if d<depth:
                s.append(f'theorem good{seq} : s{seq}.ready {cap} 4 = true := Book.join_ready good{a} good{b} (by kernel_rfl)\n')
            if K==5:
                if d==0:s.append(f'theorem size1 : s1.size = 53130 := by kernel_rfl\n')
            else:
                if d==depth:s.append(f'theorem size{seq} : s{seq}.size = {h-l} := by kernel_rfl\n')
                if d<depth:s.append(f'theorem size{seq} : s{seq}.size = {h-l} := Book.join_size size{a} size{b}\n')
            if d<=depth:emit(f'{mark}Init{seq}',''.join(s))
            return f's{seq}'
        return e
    work(1,[])
small=comb(cap,4)
at={q:i for i,q in enumerate(pix)}
rev={i:k for k,i in enumerate(order)}
def early(e):
    return all(i<=z for i,z in enumerate(sorted(z for a in e for z in pix[a])))
def item(e):
    w,rep,i,*ng=e
    l=[i]
    if not ng:
        assert early([i]*K)
        code=".empty"
    elif len(ng)==1 and (i<small)==(ng[0]<small):
        code=f'(.move {address[ng[0]]})'
    else:
        extra=0
        if len(ng)==1:
            extra=next(j for j in range(K-1) if early([i]*(K-1-j)+[ng[0]]*(j+1)))
        if rep:assert rep==K-len(ng)
        assert i<small and early([i]*(K-len(ng)-extra)+ng+[ng[0]]*extra)
        z=f'(.tip {address[ng[-1]]})'
        for a,b in reversed(list(zip(ng,ng[1:]))):
            if rep:
                q=at[tuple(map(min,pix[a],pix[b]))]
                l.append(q)
                tag=f'(some {address[q]})'
            else:tag='none'
            z=f'(.link {address[a]} {tag} {z})'
        code=f'(.path {extra} {z})'
    return f'⟨{w},{address[i]},{code}⟩',l,ng,w

def source(path):
    with gzopen(path,'rt')as f:
        r,k,scale,margin=map(int,next(f).split())
        if (r,k)!=(5,K) or scale<1:raise ValueError
        data=[tuple(map(int,l.split()))for l in f]
    return data,scale

def rank(row):
    # Put correlated edits into the same chunk to keep the generated terms small.
    i,j=row[2],row[3]if len(row)>3 else row[2]
    return rev[i],rev[j]
def split(data,b):
    return (data[j:j+b]for j in range(0,len(data),b))

def make(data,scale,rows=200,steps=4):
    pos=[0]*len(order);neg=pos.copy()
    names={q:'s'+str(q)for q,(l,h,p,d)in paths.items()if d<=depth or d in mid}
    source=mark+'Init1'
    x=0;midx=['s1']
    audit=[]
    data.sort(key=rank)
    for num,parts in enumerate(split(data,rows*steps),1):
        nextfile=f'{prefix}L{num}'
        check=f'{prefix}C{num}'
        body=[header([source])]
        checkbody=[header([nextfile,wide+'Audit'])]
        first=x
        for b in split(parts,rows):
            x+=1
            changed=set()
            strings=[]
            for e in b:
                v,l,g,w=item(e)
                for i in l:pos[i]+=w;changed.add(rev[i])
                for i in g:neg[i]+=w;changed.add(rev[i])
                strings.append(v)
            changed=sorted(changed)
            def updated(seq):
                lo,hi,p,d=paths[seq]
                hit=bisect.bisect_left(changed,lo)<bisect.bisect_left(changed,hi)
                if not hit and seq in names:return names[seq]
                if lo+1==hi:
                    i=order[lo]
                    return f'(.leaf 0x{codes[i]:x} {pos[i]} {neg[i]})'
                a,b=children(seq)
                e=f'(.fork {updated(a)} {updated(b)})'
                if hit and (d<=depth or d in mid):
                    names[seq]=s=f'{prefix}v{x}_{seq}'
                    body.append(f'noncomputable def {s} : Book := {e}\n')
                    return s
                return e
            s=updated(1)
            midx.append(s)
            stamp=f'{prefix}items{x}'
            checkbody.append('noncomputable def '+stamp+' : List Entry := [\n  '+',\n  '.join(strings)+']\n')
            checkbody.append(f'lemma {prefix}match{x} : run {cap} 4 {K} {stamp} {midx[-2]} = some {s} := by kernel_rfl\n')
        checkbody.append(f'theorem {prefix}ok{num} {{H G : Family {cap}}} (h : Allowed {cap} 4 {K} H G)\n')
        checkbody.append(f'    (h{first} : Safe 4 H G {midx[first]}) : Safe 4 H G {midx[-1]} := by\n')
        for q in range(first+1,x+1):
            checkbody.append(f'  have h{q} := sound h (by decide) (by decide) (by decide) h{q-1} {prefix}items{q} {prefix}match{q}\n')
        checkbody.append(f'  exact h{x}\n')
        emit(nextfile,''.join(body));emit(check,''.join(checkbody))
        source=nextfile
        audit.append((num,check,first,x))
    print('chunks',x,'stages',num,'source',nextfile,'audit',check,flush=True)
    goalA=scale*ratio.numerator;goalB=scale*ratio.denominator
    assert min(pos[i]-neg[i]-(goalA if i<small else -goalB)for i in order)>=0
    # Cover checks in small subtrees. Each is a direct kernel reduction.
    cov=[]
    for group in range(low//4):
        f=f'{prefix}Z{group}'
        out=[header([nextfile])]
        for j in range(low+4*group,low+4+4*group):
            out.append(f'theorem {prefix}paid{j} : {names[j]}.covered {cap} 4 {goalA} {goalB} = true := by kernel_rfl\n')
        emit(f,''.join(out));cov.append(f)

if __name__=='__main__':
    if K==7:
        import tempfile
        from regroup7 import regroup
        with tempfile.TemporaryDirectory() as d:
            output=root
            root=Path(d)
            grid()
            data,scale=source(certificate)
            make(data,scale)
            regroup(root,output)
        sys.exit(0)
    grid()
    data,scale=source(certificate)
    make(data,scale)
