"""Simultaneous binary split construction for k = T-3. Python 3.11."""
from itertools import product

def times_x(a, negacyclic):
    return [(-1 if negacyclic else 1)*a[-1]]+a[:-1]

def op(a,sign,negacyclic=True):
    return [x+sign*y for x,y in zip(a,times_x(a,negacyclic))]

def prod(a,k,negacyclic=True):
    for _ in range(k):
        a = op(a,-1,negacyclic)
    for _ in range(2):
        a = op(a,+1,negacyclic)
    return a

def divide(a):
    # In Z[X]/(1+X^u) divide by 1-X via running sums.
    z,r = divmod(sum(a),2)
    assert not r
    m = -z
    out = []
    for x in a:
        m += x
        out.append(m)
    assert m==z
    return out

def alternate(a):
    return [x if i%2==0 else -x for i,x in enumerate(a)]

def normalized(D,q):
    # A constant on either parity is free on the two zero roots.
    D = D+[0]*(q-len(D))
    assert D[1:]==D[:0:-1]
    if D[q//2]%4:
        for i in range(0,q,2):
            D[i] += 2
    assert D[q//2]%4==0
    return D

def construct(T,trace=False):
    k = T-3
    B = 2**(T//2)
    S = [B//4,B//4,-B//4,-B//4]
    D = [-1]
    u,n = 4,B
    large = changed = 0
    while u<T:
        C = 2**(T//u-1)
        D = normalized(D,u)
        D = (D[:u//2]+[D[u//2]//2]+[0]*(u-1)
             +[D[u//2]//2]+D[u//2+1:])
        assert len(D)==2*u and D[1:]==D[:0:-1]
        initial = prod([a-b for a,b in zip(D,D[u:])],k)
        assert not any(x%C for x in initial)
        d = [x//C for x in initial]
        assert d==d[::-1] and all(x%2 for x in d)
        active = [i for i in range(u) if abs(S[i])*u==n]
        assert sorted(i%4 for i in active)==[0,1,2,3]
        bit = [0]*4
        for i in active:
            bit[i%4] = ((1 if d[i]%4==1 else -1)-d[i])//4 % 2
        assert bit==bit[::-1]
        a = [(x+4*bit[i%4]+4)%8-4 for i,x in enumerate(d)]
        assert all(abs(a[i])==1 for i in active)
        assert a==a[::-1]
        large += sum(abs(x)>1 for x in a)
        changed += sum(bit)
        if trace:
            print("u",u,"active",active,"bits",bit,"threes",sum(abs(x)>1 for x in a))
        # H = C (a-d) / (4 (1-X)^(k-1)(1+X)).
        H = [C*((x-y)//4) for x,y in zip(a,d)]
        for _ in range(k-1):
            H = divide(H)
        H = alternate(divide(alternate(H)))
        for i,x in enumerate(H):
            for j in range(0,u,2):
                D[i+j] += 2*x
        # Add 2 (1+X^2+...+X^(u-2)) H as an ordinary polynomial.
        both = [x+sign*C*y for sign in (1,-1) for x,y in zip(S,a)]
        assert not any(x%2 for x in both)
        S = [x//2 for x in both]
        n += u*C
        u *= 2
        assert S==[-x for x in S[::-1]]
        assert n==u*max(map(abs,S))
        assert all(abs(x)*u==n or abs(x)*u<=n-u*C for x in S)
        assert prod(D+[0]*(u-len(D)),k,False)==S
    assert n%T==0 and n//T%2
    assert D[0]%2 and not any(x%2 for x in D[1:])
    assert all(x%2 and abs(x)*T<=n for x in S)
    D = normalized(D,T)
    assert prod(D,k,False)==S
    print("T",T,"bits",n.bit_length(),"excess",n-B,"changed bits",changed,"threes",large)
    return n

def small(T):
    # Test every pair-representative sign choice at length T only.
    hits = 0
    for s in product((-1,1), repeat=T//2):
        a = list(s)+[-x for x in s[::-1]]
        if all(sum(x*i**d for i,x in enumerate(a))==0 for d in range(T-3)):
            hits += 1
    print("actual reflected words at length",T,hits)
    assert not hits

for T in (8,16,32,64,128,256,512):
    construct(T,T==64)
for T in (8,16):
    small(T)
