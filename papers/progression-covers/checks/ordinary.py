"""Exact controls for the ordinary moments. Python standard library."""
from fractions import Fraction as F
from itertools import product
from math import isqrt


def triangles(w):
    # Break at the zeros of the affine members on both sides of zero.
    a = {F(-2), F(0), F(2)}
    for t in (w-1,w,w+1):
        if t and abs(1/t)<2:
            a.add(-1/t)
    a = sorted(a)
    def f(t):
        return max(0, abs(1+w*t)-abs(t))
    return sum((f(x)+f(y))*(y-x)/2 for x,y in zip(a,a[1:]))


def shape():
    cnt = 0
    for i in range(-2048,2049):
        w = F(i,256)
        q = triangles(w)
        assert q >= 1+min(w*w,1)/3
        if abs(w)<=F(1,2):
            assert q == 1/(1-w*w)
        cnt += 1
    print("piecewise linear integrals", cnt)
    controls = 0
    # Q=16(x-1/2)^2-1, B=4Q^2(5-Q)/25. A tangency at Q=5/2.
    for p in (8,12,16,24):
        N = 2**p
        z = F(1,N*N)
        for i in range(-256,257):
            Q = F(5,2)+F(i,256*N)
            B = 4*Q**2*(5-Q)/25
            assert Q-B == Q*(5-2*Q)**2/25
            assert 0<=Q-B<=z/2
            val = (max(Q,abs(B+z))+max(Q,abs(B-z)))/2
            assert val-Q >= z/4
            controls += 1
        for i in range(-512,1537):
            Q = F(i,512)
            if abs(Q)< F(1,16):
                continue
            B = 4*Q**2*(5-Q)/25
            for sign in (-1,1):
                assert abs((1-16*z)*B+sign*z)<=abs(Q)
                controls += 1
    print("double-contact and scaling controls", controls)


def cyclic():
    # Normalized p=7 residual order five with six odd classes.
    # Enumerate literal vectors up to the exhibited reflected cost.
    p, s = 7, 5
    def allowed(v):
        for i in range(s-1):
            t=0
            u=[]
            for x in v:
                t += x
                u.append(t)
            assert t==0
            if sum(u)%p:
                return False
            v=tuple(x-sum(u)//p for x in u)
        return True
    candidates = []
    values = range(-7,8,2)
    for tail in product(values,repeat=6):
        cost = sum(x*x for x in tail)
        if cost>70:
            continue
        v=(-sum(tail),)+tail
        cost += v[0]**2
        if cost<=70 and allowed(v):
            candidates.append((cost,v))
    lo = min(w for w,x in candidates)
    anti = min(w for w,x in candidates if all(x[j]==-x[-j] for j in range(p)))
    skew = sorted(set(sum(t**3 for t in x) for w,x in candidates if w==lo))
    assert (lo, anti) == (42,70)
    assert 0 not in skew
    print("seven slots, normalized ordinary / reflected",lo,anti,"ordinary third sums",skew)


def exponent():
    a=10**14
    r=isqrt(129*a*a)
    u,v=(5+F(r,a))/26,(5+F(r+1,a))/26
    assert 13*u*u-5*u < 2 < 13*v*v-5*v
    assert F(18075820,10**8)**2 < 4*(1-v)**2*(2-1/u)/(2+v)**2
    assert 4*(1-u)**2*(2-1/v)/(2+u)**2 < F(18075821,10**8)**2
    print("0.18075820 < exponent < 0.18075821")


if __name__ == "__main__":
    shape()
    cyclic()
    exponent()
