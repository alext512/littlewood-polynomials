"""Part D, Sections 10-12. Projected simultaneous corrections."""
from fractions import Fraction as F
from itertools import product
from math import comb, lcm


def solve(G,r):
    n=len(r)
    A=[list(map(F,row))+[F(x)] for row,x in zip(G,r)]
    for j in range(n):
        assert A[j][j]>0
        v=A[j][j]
        A[j]=[x/v for x in A[j]]
        for k,b in enumerate(A):
            if k!=j and b[j]:
                A[k]=[x-b[j]*y for x,y in zip(b,A[j])]
    x=[a[-1] for a in A]
    assert all(sum(a*t for a,t in zip(row,x))==v for row,v in zip(G,r))
    return x


def poly_targets(v, columns):
    return [sum(a*b for a,b in zip(v,f) if b) for f in columns]


def check(d,paired,D,cp=120):
    # The tile is palindromic. D <= d controls all desired prime orders.
    ps=(3,5)
    F0=[(-1)**min(i,cp-1-i) for i in range(cp)]
    for _ in range(d):
        F0=F0+[-x for x in F0]
    n=len(F0)
    sigma=(-1)**d
    assert F0==[x*sigma for x in reversed(F0)]
    cols=[[i**j*((i%p==a)-(i%p==0)) for i in range(n)]
          for p in ps for a in range(1,p) for j in range(D)]
    assert not any(poly_targets(F0,cols))
    # Two step sizes in the reserved set. Nonzero discrepancy placed in a
    # weak run, plus a literal pair of runs.
    H=[range(0,n,4),range(3,n,4),range(1,n,8),range(6,n,8)]
    weak=[range(2,n,8),range(5,n,8)]
    literal=[]
    # 0,3 mod 4 and 1,6,2,5 mod 8 already partition the whole interval.
    # Split off 1,6 mod 8 if D=1. These runs remain literal.
    if D==1:
        literal=H[2:]
        H=H[:2]
    allruns=H+weak+literal
    assert sorted(i for r in allruns for i in r)==list(range(n))
    low=[[(i in r)*i**j for i in range(n)] for r in allruns for j in range(d)]
    assert not any(poly_targets(F0,low))
    w0=[0]*n
    for r in literal:
        for i in r:
            w0[i]=512*F0[i]
    for j in range(d+1):
        i=weak[0][j+2]
        w0[i]=(-1)**j*comb(d,j)
        if paired:
            w0[n-1-i]=sigma*w0[i]
    assert not any(poly_targets(w0,low))
    mismatch=poly_targets(w0,cols)
    assert any(mismatch)
    # Compute each residual with integer coordinates up to an explicit scalar.
    residuals=[]
    for col in cols:
        R=[F(0)]*n
        for r in H:
            gram=[[sum(i**(a+b) for i in r) for b in range(d)] for a in range(d)]
            y=[sum(i**a*col[i] for i in r) for a in range(d)]
            coeffs=solve(gram,y)
            for i in r:
                R[i]=col[i]-sum(x*i**b for b,x in enumerate(coeffs))
        scale=lcm(*(x.denominator for x in R))
        residuals.append([int(x*scale) for x in R])
    for R in residuals:
        assert not any(poly_targets(R,low))
    # Solve the exact real-indicator version of the projected Gram system.
    G=[poly_targets(col,residuals) for col in cols]
    c=solve(G,[-x for x in mismatch])
    sc=lcm(*(x.denominator for x in c))
    inc=[sum(int(x*sc)*e for x,e in zip(c,tup)) for tup in zip(*residuals)]
    if paired:
        inc=[x+sigma*y for x,y in zip(inc,inc[::-1])]
        sc*=2
    new=[w*sc+z for w,z in zip(w0,inc)]
    assert not any(poly_targets(new,cols))
    assert not any(poly_targets(new,low))
    assert all(inc[i]==0 for r in literal+weak for i in r)
    assert all(abs(new[i])<128*sc for r in weak+H for i in r)
    if paired:
        assert new==[sigma*x for x in reversed(new)]
    return n,len(cols),max(abs(x) for x in inc).bit_length()-sc.bit_length()


if __name__=='__main__':
    sizes=[]
    for d,paired,D in product([2,3],[False,True],[1,2]):
        sizes.append(check(d,paired,D))
    print("projected simultaneous corrections",len(sizes),"lengths",sorted({x[0] for x in sizes}),
          "columns",sorted({x[1] for x in sizes}),"max delta (bit gap from unit)",max(x[2] for x in sizes)-9)
