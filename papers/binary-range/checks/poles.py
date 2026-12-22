"""Exact coefficient tests for the local transfer in Part V.
We interpolate W^c using rational sibling solves and check all coefficient
identities against the full integer binomial. No root field or finite precision.
"""
import math,random,itertools
from math import comb,factorial
from fractions import Fraction as F

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

def fold(a,n):return [sum(a[i::n]) for i in range(n)]
def substep(a,r):return [x-y for x,y in zip(a,a[-r:]+a[:-r])]
def xpow(e):return [(-1)**i*comb(e,i) for i in range(e+1)]
def multiply(A,B):
    C=[0]*(len(A)+len(B)-1)
    for i,a in enumerate(A):
        if a:
            for j,b in enumerate(B):
                if b:C[i+j]+=a*b
    return C
def qpower(a,e,step):
    while e:
        a=substep(a,step);e-=1
    return a
def v(n,p):
    if n==0:return math.inf
    if isinstance(n,F):return v(n.numerator,p)-v(n.denominator,p)
    t=0
    while n%p==0:t+=1;n//=p
    return t
def interpolate(p,P,c):
    # W values where r=1 have only the constant term.
    W=[1]+[0]*(p-1)
    a=xpow(c*P)
    r=p
    while r<=P:
        out=[0]*(p*r)
        f=fold(a,p*r)
        m=c*P//r
        for s in range(r):
            u=f[s::r]
            # Invert m differences on the mean-zero hyperplane.
            tot=sum(u)
            x=[F(t)-F(tot,p) for t in u]
            for i in range(m):
                assert sum(x)==0
                x=list(itertools.accumulate(x))
                avg=sum(x)/p
                x=[y-avg for y in x]
            z=[y+F(W[s],p) for y in x]
            assert all(y.denominator==1 for y in z)
            out[s::r]=list(map(int,z))
        assert fold(out,r)==W
        assert qpower(out,m+1,r)==substep(f,r)
        W=out
        r*=p
    return W
def low(G,e):
    # Taylor coefficients at 1 in powers of (1-X), with exact remainder.
    g=[]
    for i in range(e):
        t=sum(G)
        g.append(t)
        if G:
            G[0]-=t
            G=list(itertools.accumulate(G))
            assert G[-1]==0
            G.pop()
    return g,G
def pole(g,p):
    # L(y) in Part V, coefficients in ordinary powers.
    e=len(g)
    a=[F(1)]
    poly=[F(0)]*e
    for i in range(e):
        for j,c in enumerate(a):poly[j]+=c*g[e-1-i]
        a=[x/(i+1) for x in multiply(a,[i+1,p])]
    assert poly[-1]==F(p**(e-1)*g[0],factorial(e-1))
    return poly
def regular(poly,P):
    # n times the finite part polynomial at n=P.
    e=len(poly)
    B=[F(1)]
    for i in range(1,e+1):
        B.append(-sum(comb(i+1,k)*B[k] for k in range(i))/(i+1))
    return [-sum(c*comb(i+1,k)*B[i+1-k]*P**(i+1-k)/(i+1)
                  for i,c in enumerate(poly) if i+1>=k) for k in range(e+1)]
def horner(a,t):
    y=0
    for x in reversed(a):y=y*t+x
    return y
def control(p,d,e,c,mode,W,rng):
    P=p**d;K=c*P-e
    assert K>0
    # Mode 1 forces the primary center zero by antisymmetry.
    if mode==1:
        assert K%2
        B=[rng.randint(-5,5) for _ in range(3)]
        G=B+[1-2*sum(B)]+B[::-1]
        t=(-(K+len(G)-1)*pow(2,-1,p))%p
        G=[0]*t+G
    elif mode==0:G=[1]
    else:
        G=[rng.randint(-3,3) for _ in range(12)]
        G.append(1-sum(G))
    actual=fold(multiply(G,xpow(K)),p*P)[::p]
    if mode==1:assert sum(actual)==0
    tilde=multiply(W,G)
    assert sum(tilde)==1
    g,J=low(tilde,e)
    R=fold(J[::p],P)
    poly=pole(g,p)
    coeff=regular(poly,P)
    assert coeff[-1]==-F(p**(e-1),factorial(e))
    D=[F(x)+horner(coeff,s)/P for s,x in enumerate(R)]
    # Parent means can be nonintegral. Compare exact rational values.
    zflat=total=activeflat=0
    r=p
    while r<=P:
        n=r//p
        A=fold(actual,r)
        par=fold(A,n)
        D1=fold(D,r)
        D0=fold(D,n)
        ref=regular(poly,r)
        RR=fold(R,r)
        assert all(D1[t]==RR[t]+horner(ref,t)/r for t in range(r))
        pred=qpower(D1,c*P//r,n)
        assert all(a-F(par[t%n],p)==pred[t] for t,a in enumerate(A)),(p,d,e,c,r,mode)
        for s in range(n):
            zero=len(set(A[s::n]))==1
            assert zero==(len(set(D1[s::n]))==1)
            if zero:
                assert all(n*D0[s]==r*y for y in D1[s::n])
                zflat+=1
                activeflat+=int(par[s]==0)
            total+=1
        r*=p
    return total,zflat,activeflat,int(sum(actual)==0)
def suite(p,d,c,limit):
    rng=random.Random(2861+100*c+3*d+p)
    W=interpolate(p,p**d,c)
    assert sum(W)==1
    cnt=[0]*4
    cases=0
    for e in range(1,min(limit+1,c*p**d)):
        for mode in ([0,1,2] if (c*p**d-e)%2 else [0,2]):
            cnt=[u+v for u,v in zip(cnt,control(p,d,e,c,mode,W,rng))]
            cases+=1
    res=dict(p=p,d=d,c=c,limit=limit,cases=cases,parents=cnt[0],uniform=cnt[1],zero=cnt[2],primary=cnt[3])
    print(res,flush=True)
    return res
def main():
    first=[(3,2,1,8),(3,3,3,10),(5,2,1,9),(5,2,2,8),(7,2,1,9)]
    extension=[(p,d,c,14) for p,d in [(3,4),(3,5),(5,3),(7,3)] for c in (1,2,3)]+[(3,6,1,12),(5,4,1,12)]
    rows=[suite(*params) for params in first+extension]
    total={k:sum(row[k] for row in rows) for k in ('cases','parents','uniform','zero','primary')}
    print('pole records',total)
    assert tuple(total.values())==(589,42578,147,147,142)

if __name__=='__main__':main()
