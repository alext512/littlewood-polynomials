"""Exact checks for integral interpolation and the phase identity.

No external packages. Integer coefficient lists are in increasing order.
"""
from functools import lru_cache
from fractions import Fraction as F
from math import gcd,comb
import random

def trim(a):
    while a and not a[-1]:a.pop()
    return a

def add(a,b,m=1):
    y=list(a)+[0]*max(0,len(b)-len(a))
    for j,u in enumerate(b):y[j]+=u*m
    return trim(y)

def mul(a,b):
    if not a or not b:return []
    y=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,u in enumerate(b):
                if u:y[i+j]+=x*u
    return trim(y)

def div(a,b):
    # All divisors here are monic.
    assert b and b[-1]==1
    t=list(a)
    out=[0]*(len(t)-len(b)+1)
    while len(t)>=len(b):
        k=len(t)-len(b)
        w=t[-1]
        out[k]=w
        for j,c in enumerate(b):t[k+j]-=w*c
        trim(t)
    return out,t

def parity(a):return trim([x%2 for x in a])

@lru_cache(None)
def phi(d):
    t=[-1]+[0]*(d-1)+[1]
    for b in range(1,d):
        if d%b==0:
            t,r=div(t,phi(b))
            assert not r
    return tuple(t)

def powers(p,n):
    t=p
    while n%t==0:t*=p
    return t

def mat_inverse_solve(a,b,integral=True):
    # Exact rational elimination, followed by an integrality check.
    n=len(b)
    rows=[list(map(F,x))+[F(y)] for x,y in zip(a,b)]
    for j in range(n):
        k=next(i for i in range(j,n) if rows[i][j])
        rows[k],rows[j]=rows[j],rows[k]
        lead=rows[j][j]
        rows[j]=[x/lead for x in rows[j]]
        for k,r in enumerate(rows):
            if k!=j and r[j]:
                c=r[j]
                rows[k]=[x-c*y for x,y in zip(r,rows[j])]
    ans=[x[-1] for x in rows]
    if not integral:return ans
    assert all(v.denominator==1 for v in ans)
    return trim(list(map(int,ans)))

def pad(a,n):
    assert len(a)<=n
    return list(a)+[0]*(n-len(a))

def construct(n,profile,primes):
    # Make the internal polynomial, then impose all external constraints
    # directly in the integral coefficient basis.
    J=[1]*n
    Q=[1]
    for d,val in profile.items():
        h=d//(d&-d)
        assert n%h==0
        for _ in range(val):Q=mul(Q,phi(d))
    lift,rem=div(J,Q)
    assert parity(rem)==[]
    H0=mul(Q,parity(lift))
    targets={}
    for p in primes:
        d=powers(p,n)
        i=1
        b=0
        while i<d:
            b+=(len(phi(i))-1)*profile.get(i,0)
            i*=p
        r=len(phi(d))-1
        targets[d]=[p**((b+r-1)//r)]*(n%d)
    t=sum(len(phi(d))-1 for d in targets)
    columns=[]
    for j in range(t):
        v=[0]*j+[2*x for x in Q]
        columns.append([x for d in targets for x in pad(div(v,phi(d))[1],len(phi(d))-1)])
    rhs=[x for d,Y in targets.items()
         for x in pad(div(add(Y,H0,-1),phi(d))[1],len(phi(d))-1)]
    poly=mat_inverse_solve(list(zip(*columns)),rhs)
    H=add(H0,mul(Q,poly),2)
    assert parity(H)==J and not div(H,Q)[1]
    A=Q
    for d,Y in targets.items():
        assert not div(add(H,Y,-1),phi(d))[1]
        A=mul(A,phi(d))
    return H,A

def exercise():
    H,A=construct(12,{1:2,3:1},[3,5])
    print("length 12 H",H)
    assert not div(add(H,[3]*3,-1),phi(9))[1]
    assert not div(add(H,[5]*2,-1),phi(5))[1]
    rng=random.Random(241)
    ntrial=0
    for n in (8,12,16,24,32,40,48,60,72,80):
        T=n&-n
        m=n//T
        for _ in range(5):
            prof={}
            for h in range(1,min(11,m+1),2):
                if m%h:continue
                room=T-(h==1)
                for power in (1,2,4,8):
                    cost=len(phi(power))-1
                    size=rng.randint(int(h*power==1),min(4,room//cost))
                    if size:
                        prof[h*power]=size
                        room-=size*cost
            ps=[p for p in (3,5,7,11,13) if powers(p,n)<=16]
            H,A=construct(n,prof,rng.sample(ps,rng.randint(1,min(len(ps),3))))
            ntrial+=1
    print("additional profiles",ntrial)

def active(n,k,p):
    # Prescribe one evaluation. Use a true least-norm representative
    # w of that remainder and verify the parity on an exact residual.
    H,A=construct(n,{1:k},[p])
    d=powers(p,n)
    size=len(A)-1
    assert n>=size
    B=pad(div(H,A)[1],size)
    col=pad([1],size)
    cols=[]
    for j in range(n):
        cols.append(col)
        col=[x-col[-1]*y for x,y in zip([0]+col[:-1],A)]
    rows=list(zip(*cols))
    gram=[[sum(a*b for a,b in zip(row,other)) for other in rows] for row in rows]
    sol=mat_inverse_solve(gram,B,False)
    den=1
    for s in sol:den=den*s.denominator//gcd(den,s.denominator)
    nums=[int(den*s) for s in sol]
    bias=[sum(x*y for x,y in zip(c,nums)) for c in cols]
    assert [sum(a*b for a,b in zip(row,bias)) for row in rows]==[x*den for x in B]
    assert max(map(abs,bias))<den
    # A (scaled) Ramanujan sum. Make the ordinary polynomial by Newton
    # interpolation on the first k samples. Integer error is checked
    # over the full interval, not assumed.
    ph=len(phi(d))-1
    assert k%ph==0
    scale=p**(k//ph)
    u=[d*(j%d==0)-(d//p)*(j%(d//p)==0) for j in range(n)]
    assert 2*max(map(abs,u))<scale
    seq=u[:k]
    delta=[]
    while seq:
        delta.append(seq[0])
        seq=[b-a for a,b in zip(seq,seq[1:])]
    g=[]
    for j in range(n):
        x=sum(comb(j,i)*z for i,z in enumerate(delta))
        assert (u[j]-x)%scale==0
        g.append((u[j]-x)//scale)
    position=F(sum(a*x for a,x in zip(u,bias)),scale*den)
    assert position.denominator==1 and (position-sum(g))%2==0 and sum(g)%2==1
    print("phase check n,k,d",n,k,d,"max |w|",round(max(map(abs,bias))/den,6),
          "sum w*u",position,"sum g mod 2",sum(g)%2)

if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for these checks")

    exercise()
    active(512,6,3)
    active(1536,18,3)
