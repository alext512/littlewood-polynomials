"""Arithmetic checks for the four tight progressions. Standard library only."""
from math import comb, prod, gcd
from itertools import permutations
from random import Random

def first():
    Q = 9*5*7*11*13*17
    assert Q == 765765 and pow(2,120,Q)==1
    def a(i):
        return pow(2,(pow(2,i,120)-i-1)%120,Q)
    assert sum(a(i) for i in range(3,123))%Q == 0
    s=a(1)+a(2)
    H=[]
    for v in range(3,243):
        h=-s*pow(2,-1,Q)%Q
        H.append(h)
        if v<17:
            T=2**v
            M=sum(2**j << (T//(2**j)-1) for j in range(1,v))
            assert M%(2*T)==T and (M+2*T*h)%Q==0
            assert -M*pow(2*T,-1,Q)%Q==h
        s+=a(v)
    assert H[:120]==H[120:] and min(H)==30711 and H.index(min(H))+3==111
    assert 19**4 < 2**18
    print("modulus",Q,"period",120,"minimum",min(H),"first at",H.index(min(H))+3)

def interpolation():
    cases=0
    for v in range(10,14):
        T=2**v
        k=T-3
        t=2**(v//3)
        d=T//t
        L=T+12*t
        assert 12*t<d
        for r,s in [(0,1),(4,5),(d//2-4,9)]:
            F={r,s,d-1-r,d-1-s}
            assert {i%4 for i in F}==set(range(4))
            omit=[i for i in range(L+1) if i%d in F]
            assert len(omit)<=4*t+4 and L-2*len(omit)>=k-1
            # Alternating coefficients evaluated at -1.
            b=1
            W=0
            for i in range(L+1):
                y=prod(i-j for j in omit)
                W+=y*y*b
                b=b*(L-i)//(i+1)
            assert W and W%(1<<(k-1))==0
            assert W<=2**L*L**(8*t+8)
            A=64*t*(2*T-1).bit_length()
            assert (4*t+6)*(2*T-1).bit_length()+W.bit_length()-(k-1)<A
            cases+=1
    print("active polynomials",cases)

# Canonical coefficients at an odd primitive pth root. Final coordinate zero.
def reduce(a):
    return [x-a[-1] for x in a]
def read(p,pairs):
    a=[0]*p
    for i,w in pairs:
        a[i%p]+=w
    return reduce(a)
def add(a,b):
    return [x+y for x,y in zip(a,b)]
def mul(a,b):
    p=len(a)
    return read(p,((i+j,x*y) for i,x in enumerate(a) for j,y in enumerate(b)))
def scale(c,a):
    return [c*x for x in a]
def mono(p,j):
    return read(p,[(j,1)])
def mate(a,m):
    return read(len(a),((m-i,w) for i,w in enumerate(a)))
def norm(a):
    p=len(a)
    cols=[mul(mono(p,i),a) for i in range(p-1)]
    return sum((-1)**sum(x>y for i,x in enumerate(s) for y in s[i+1:]) *
               prod(cols[i][x] for i,x in enumerate(s)) for s in permutations(range(p-1)))
def theta(p,A):
    return read(p,((j,j*w) for j,w in A))
def correction():
    rng=Random(1530)
    cases=0
    for p in (3,5):
        a=read(p,((i,-1) for i in range(1,(p+1)//2)))
        assert add(a,mate(a,0))==mono(p,0)
        # p = sum_{j=1}^{p-1} (1-zeta^j)
        inv=read(p,((i,p-1-i) for i in range(p-1)))
        assert mul(inv,read(p,[(0,1),(1,-1)]))==scale(p,mono(p,0))
        for q in (p,p**2,p**3):
            for d in (16,32,64):
                for _ in range(12):
                    m=2*d*q*rng.randrange(1,100)-1
                    target=read(p,((j,rng.randrange(9*d)) for j in range(p)))
                    z=add(target,mate(target,m))
                    e=scale(pow(p,-1,d),mul(inv,mul(a,z)))
                    e=[x%d for x in e]
                    e=[e[i]-(e[i-1] if i else 0) for i in range(p)]
                    assert sum(e)==0
                    rows=[]
                    for r,sign in ((2,1),(3,-1)):
                        for i,c in enumerate(e):
                            j=r+d*((i-r)*pow(d,-1,q)%q+q*rng.randrange(-4,5))
                            rows.extend([(j,sign*c),(m-j,-sign*c)])
                    sums=[0]*q
                    for j,w in rows:
                        sums[j%q]+=w
                    assert not any(sums)
                    assert all(x%d==0 for x in add(z,theta(p,rows)))
                    cases+=1
    print("opposite transfers",cases)

def kernel():
    def dual(p,pairs):
        return read(p,pairs),theta(p,pairs)
    def times(v,w):
        a,b=v
        c,d=w
        return mul(a,c),add(mul(a,d),mul(b,c))
    cases=0
    for T in (32,64,128):
        k=T-3
        d=T//(2**((T.bit_length()-1)//3))
        orders={}
        for l in range(3,2*k+1,2):
            if all(l%i for i in range(2,l)):
                q=l
                while q*l<=2*k:
                    q*=l
                orders[l]=q
        for p in (3,5):
            for root in (p,8-p):
                L=dual(root,[(2,1)])
                L=times(L,dual(root,[(0,1),(d*T,-1)]))
                D=dual(root,[(0,1),(d,-1)])
                for _ in range(k-1):
                    L=times(L,D)
                for size in list(orders.values())+[8-p]:
                    L=times(L,dual(root,[(d*j,1) for j in range(size)]))
                value,derivative=L
                assert not any(value)
                if root==p:
                    assert norm(derivative)==(d*orders[p])**(p-1)*p**(k-1)
                else:
                    assert not any(derivative)
                cases+=1
    print("kernel derivative norms and extra zeros",cases)

def contrasts():
    # The 52 translates of a monic degree-eight polynomial are independent.
    a=[1]
    for f in ([-1,1],[1,1],[1]*3,[1]*5):
        a=[sum(x*y for i,x in enumerate(a) for j,y in enumerate(f) if i+j==l)
           for l in range(len(a)+len(f)-1)]
    assert len(a)==9 and a[-1]==1
    orders=[]
    for d in range(1,61):
        if 60%d:
            continue
        def mu(b):
            if any(b%(j*j)==0 for j in range(2,b+1)):
                return 0
            return (-1)**sum(b%j==0 and all(j%i for i in range(2,j)) for j in range(2,b+1))
        def ram(h):
            return sum(j*mu(d//j) for j in range(1,d+1) if gcd(d,h)%j==0)
        if not sum(x*y*ram(i-j) for i,x in enumerate(a) for j,y in enumerate(a)):
            orders.append(d)
    assert orders==[1,2,3,5]
    print("60-site contrasts",60-len(a)+1,"retained",*orders)

if __name__=="__main__":
    first()
    interpolation()
    correction()
    kernel()
    contrasts()
