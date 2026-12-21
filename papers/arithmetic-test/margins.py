"""Exact small checks for the box test and the first exception estimate.
Run python -I -B margins.py under Python 3.11 or later with assertions.
These checks illustrate the arguments. The asymptotic proofs use no test data.
"""
from fractions import Fraction as Q
from itertools import product
from math import comb, factorial
from time import process_time

if not __debug__:
    raise SystemExit('Run with assertions enabled')


def trim(a):
    while a and not a[-1]:
        a.pop()
    return a


def mul(a,b):
    v=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                v[i+j]+=x*y
    return trim(v)


def power(a,k):
    b=[1]
    for _ in range(k):
        b=mul(b,a)
    return b


def divrem(a,b,parity=False):
    """Monic division. Ascending coefficients."""
    assert b[-1]==1
    v=list(a)
    out=[0]*(len(v)+1-len(b))
    for i in reversed(range(len(out))):
        x=v.pop()
        if parity:
            x%=2
        out[i]=x
        if x:
            for j,y in enumerate(b[:-1]):
                v[i+j]-=x*y
    if parity:
        v=[x%2 for x in v]
    return trim(out),trim(v)


def block(m,k,a):
    """All retained primary orders, b_d, P, V and W."""
    assert k < 2**m and 0<a<=Q(7,8)
    rows=[]
    # d beyond this endpoint cannot pass by log_2 d <= sqrt d.
    # Increase d up to a monotone sharper cutoff from d/log_2 d.
    Y=max(16,(2*k*a.denominator//(a.numerator*m)+1)**2)
    while Y>=32:
        h=Y//2
        if 2*k*a.denominator*h.bit_length()>=a.numerator*m*h:
            break
        Y=h
    assert Y<=50000
    prime=[False,False]+[True]*(Y-1)
    P=power([-1,1],k)
    V=[1]
    odd=1
    for p in range(2,Y+1):
        if not prime[p]:
            continue
        for z in range(p*p,Y+1,p):
            prime[z]=False
        d=p
        while d<=Y:
            r=d-d//p
            if (p**(k*a.denominator)).bit_length()<=r*a.numerator*m:
                break
            b=0
            t=1
            while b<k:
                t*=b+1
                if (p**k * t**r).bit_length() <= r*(b+1)*(m+1):
                    break
                if p**k*t**r==1<<(r*(b+1)*(m+1)):
                    break
                b+=1
            phi=[int(i%(d//p)==0) for i in range(r+1)]
            P=mul(P,power(phi,b))
            V=mul(V,phi)
            rows.append((d,p,r,b))
            if p>2:
                odd*=p
            d*=p
    W=odd*(1<<(len(P)+len(V)-2).bit_length())
    return rows,P,V,W


def normalized_vectors(n,p,k):
    """Enumerate the signed class candidates from the one-prime condition."""
    cap=[(n-1-i)//p+1 for i in range(p)]
    b,u=divmod(k-1,p-1)
    c=p**b
    opts=[range(-v,v+1,2) for v in cap]
    opts=[[x//c for x in row if x%c==0] for row in opts]
    return [z for z in product(*opts)
            if not sum(z) and all(sum(x*comb(i,j) for i,x in enumerate(z))%p==0
                                  for j in range(1,u+1))]


def warning():
    rows,P,V,W=block(5,7,Q(7,8))
    assert rows==[(2,2,1,1),(3,3,2,0)] and W==48
    assert not divrem([1]*48,mul(P,V),True)[1]
    v5=normalized_vectors(48,5,7)
    v7=normalized_vectors(48,7,7)
    assert v5==[(-2,0,2,-1,1),(2,0,-2,1,-1)]
    assert len(v7)==20
    # Compare forced signs without needing any completion.
    for a,b in product(v5,v7):
        assert any(abs(a[j%5])==2 and b[j%7] and a[j%5]*b[j%7]<0
                   for j in range(48))
    # Independently enumerate signs on the six unforced sites.
    counts=[]
    words=[]
    for b in v7:
        for t in product((-1,1),repeat=6):
            if not sum(t):
                words.append([b[j%7] if j%7!=6 else t[j//7] for j in range(48)])
    for h in range(7):
        words=[w for w in words if not sum(x*j**h for j,x in enumerate(w))]
        counts.append(len(words))
    assert not words
    print('48:7 zero tuple passes the coarse test, forced pairs',len(v5)*len(v7),
          'independent exact moment counts',counts)


def gauge(n):
    """(1) through h=2 and F(-1)=8. Exhibit matching primal and dual."""
    assert n%8==4
    x=[2*j+1-n for j in range(n)]
    y=[(-1)**j for j in range(n)]
    # For every real w supported in the unit box and killing 1,j,j^2,
    # dot(y,w)=dot(y-a*x,w)<=||y-a*x||_1 for each choice of a.
    t=sorted((Q(u,v),abs(v)) for u,v in zip(y,x))
    left=0
    total=sum(w for _,w in t)
    for a,w in t:
        left+=w
        if 2*left>=total:
            break
    r=[u-a*v for u,v in zip(y,x)]
    w=[(z>0)-(z<0) for z in r]
    error=sum(u*v for u,v in zip(w,x))
    cap=sum(abs(v) for z,v in zip(r,x) if not z)
    assert cap>=abs(error)
    for j in range(n):
        if not r[j]:
            w[j]=Q(error*(1 if x[j]<0 else -1),cap)
    assert max(map(abs,w))==1 and w==[-z for z in w[::-1]]
    assert all(not sum(v*i**h for i,v in enumerate(w)) for h in range(3))
    D=sum(map(abs,r))
    assert sum(v*u for v,u in zip(w,y))==D
    c=Q(8)/D
    f=[c*z for z in w]
    rem=divrem(f,mul(power([-1,1],3),[1,1]))[1]
    assert rem==[1,-3,3,-1]
    assert c == Q(8*(n-1),n*(n-2))
    return c


def boundary():
    rows,P,V,W=block(3,3,Q(7,8))
    assert rows==[(2,2,1,0)] and W==8
    for n in range(4,518,8):
        u,r=divrem([1]*n,P,True)
        assert not r and divrem(u,V,True)[1]==[1]
    c=[gauge(n) for n in range(4,518,8)]
    assert all(a>b for a,b in zip(c,c[2:]))
    # At (12,3) also check all signs, with the extra top nonzero.
    words=[]
    for f in product((-1,1),repeat=12):
        if not divrem(f,P)[1]:
            words.append((sum(x*(-1)**j for j,x in enumerate(f)),
                          sum(x*j**3 for j,x in enumerate(f))))
    assert (8,-198) in words and len(words)==2 and all(abs(u)==8 and v!=0 for u,v in words)
    print('alternating gauges',len(c),'first values',*[str(x) for x in c[:5]],
          '12:3 actual pairs',words)


def poly_checks():
    from random import Random
    rand=Random(31129)
    passages=paddings=0
    for m in range(3,10):
        X=2**m
        for k in range(1,m+1):
            # Complementary Thue-Morse halves of arbitrary order k.
            c=2**k
            first=[(-1)**i.bit_count() for i in range(c)]
            for a in (Q(1,2),Q(7,8)):
                rows,P,V,W=block(m,k,a)
                PV=mul(P,V)
                assert all(2**((m+1)*r*b) < p**k*factorial(b)**r and
                           2**((m+1)*r*(b+1)) >= p**k*factorial(b+1)**r
                           for d,p,r,b in rows)
                # (34) by binary powering of z via the integer recurrence,
                # using u_{2b}=u_b + z^b u_b to keep the list short.
                z=[0,1]
                word=[1]
                result=[]
                mon=[1]
                def add(u,v):
                    h=max(len(u),len(v))
                    return trim([(x+y)%2 for x,y in
                                 zip(u+[0]*(h-len(u)),v+[0]*(h-len(v)))])
                def mm(u,v):
                    return divrem(mul(u,v),PV,True)[1]
                v=W
                while v:
                    if v%2:
                        result=add(result,mm(mon,word))
                        mon=mm(mon,z)
                    z,word=mm(z,z),add(word,mm(word,z))
                    v//=2
                assert not result
                for l in sorted(set([X//c, 2*X//c-1])):
                    for folded in (False,True):
                        s=[rand.choice((-1,1)) for _ in range(l)]
                        if folded:
                            s[(l+1)//2:]=s[:l//2][::-1]
                        f=[a0*b for a0 in s for b in first]
                        n=len(f)
                        G,r0=divrem(f,P)
                        assert not r0
                        G=divrem(G,V)[1]
                        U,r0=divrem([1]*n,P,True)
                        assert not r0
                        assert [x%2 for x in G]+[0]*(len(V)-1-len(G))==(
                            divrem(U,V,True)[1]+[0]*(len(V)-1))[:len(V)-1]
                        assert mul(P,G)==divrem(f,PV)[1]
                        if folded:
                            q=G+[0]*(n+1-len(P)-len(G))
                            assert divrem(q[::-1],V)[1]==G
                        passages+=1
                        if n+2*W<2*X:
                            paddings+=1
                            N=n+2*W
                            zG=divrem([0]*W+G,V)[1]
                            pad=[0]*W+f+[0]*W
                            assert mul(P,zG)==divrem(pad,PV)[1]
                            U,r0=divrem([1]*N,P,True)
                            assert not r0
                            assert trim([x%2 for x in zG])==divrem(U,V,True)[1]
                            if folded:
                                q=zG+[0]*(N+1-len(P)-len(zG))
                                assert divrem(q[::-1],V)[1]==zG
    print('parameter / remainder checks',passages,'centered paddings',paddings)


def powers_check():
    # Test the elementary exponent minimization on a dense rational grid.
    # This is independent of the prime number theorem.
    for i in range(1025):
        x=Q(i,1024)
        if x<=Q(1,64):
            assert max(Q(1,8),8*x)-x<=Q(1,4)
        elif x>=Q(49,64):
            assert 1-x<=Q(1,4)
        else:
            assert x<=(x+Q(1,4))**2
    print('clipped exponent comparisons',1025)


if __name__=='__main__':
    t=process_time()
    warning()
    boundary()
    poly_checks()
    powers_check()
    print('CPU seconds',process_time()-t)
