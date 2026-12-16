"""Independent exact check of path overlaps. Python 3.10+ without helpers."""
from itertools import combinations as C
from math import comb
from fractions import Fraction
from pathlib import Path
import gzip,sys
def require(cond):
    if not cond: raise ValueError('invalid certificate')
def earlier(a,b):
    return len(a)==len(b) and all(t<=u for t,u in zip(a,b))
def fits(teams):return all(i<=z for i,z in enumerate(sorted(z for a in teams for z in a)))
def verify(file):
    with gzip.open(file,'rt',encoding='ascii')as f:
        r,k,scale,margin=map(int,f.readline().split())
        m=r*k-1;d=m-k+1
        require(r>=2 and k>=2 and scale>0 and margin>=0)
        goal=Fraction(comb(d,r),comb(m,r-1)-comb(d,r-1))
        a,b=goal.numerator*scale,goal.denominator*scale
        H=list(C(range(m),r-1));G=list(C(range(m),r))
        W=H+G;h=len(H);at={q:i for i,q in enumerate(W)}
        count=[0]*k
        residual=[-a]*h+[b]*len(G)
        for t,line in enumerate(f,2):
            wt,reps,i,*N=map(int,line.split())
            require(wt>0 and 0<=reps<k and all(0<=j<len(W)for j in [i]+N))
            P=[i]
            if reps:
                require(i<h and len(N)+reps==k and all(j>=h for j in N))
                require(fits([W[i]]*reps+[W[j]for j in N]))
                for l,j in zip(N,N[1:]):
                    P.append(at[tuple(map(min,W[l],W[j]))])
            elif i>=h:
                require(len(N)==1 and earlier(W[i],W[N[0]]))
            elif len(N)==1 and N[0]<h:
                require(earlier(W[N[0]],W[i]))
            else:
                require(len(N)<k and all(j>=h for j in N))
                require(any(fits([W[i]]*(k-u)+([W[N[0]]]*u if len(N)==1 else [W[j] for j in N]))
                       for u in (range(1,k) if len(N)==1 else [len(N)])))
            count[reps]+=1
            for j in P:residual[j]+=wt
            for j in N:residual[j]-=wt
        require(min(residual)>=0)
        for i,E in enumerate(W):
            on_star=(E[0]<k-1)==(i<h)
            require(residual[i]==0 if on_star else residual[i]>=margin)
        print(f'r={r} k={k} a={goal} margin={Fraction(margin,b)} rows={count} OK')

if __name__=='__main__':
    files=sys.argv[1:] or sorted(Path(__file__).parent.glob('path_*_*.txt.gz'))
    require(len(files)>0)
    for f in files:verify(f)
