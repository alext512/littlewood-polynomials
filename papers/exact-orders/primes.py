"""Part D. Integer representatives, reversal and valuation losses."""
from fractions import Fraction as F
from itertools import product, accumulate
from math import comb, gcd
from random import Random


def mul(a,b):
    r = [0]*(len(a)+len(b)-1)
    for i,c in enumerate(a):
        if c:
            for j,h in enumerate(b):
                r[i+j] += c*h
    return r


def power(a,d):
    r = [1]
    for _ in range(d):
        r = mul(r,a)
    return r


def divrem(a,b):
    assert b[-1] == 1
    m = len(b)-1
    r = list(a)+[0]*max(0,m-len(a))
    q = [0]*(len(r)-m)
    for i in reversed(range(m,len(r))):
        c = q[i-m] = r[i]
        if c:
            for j,h in enumerate(b):
                r[i-m+j] -= c*h
    assert not any(r[m:])
    return q,r[:m]


def invert(A,B,d):
    # Recover Q from (1-X)^d Q = A modulo the monic B.
    # Solve one integral difference at a time, independently of the ideal bound.
    r = divrem(A,B)[1]
    for _ in range(d):
        c,rem = divmod(sum(r),sum(B))
        assert not rem
        g = list(accumulate((r+[0])[i]-c*h for i,h in enumerate(B)))
        assert g[-1] == 0
        r = g[:-1]
    assert divrem(mul(power([1,-1],d),r),B)[1] == divrem(A,B)[1]
    return r


def diff_at_one(word, k):
    return [sum(c*comb(i,j) for i,c in enumerate(word)) for j in range(k)]


def local_lift(f,p,D,d,step):
    # Lift each progression independently to the first d+D(p-1) sites.
    n = len(f)
    mod = mul(power([-1,1],d),power([1]*p,D))
    assert gcd(p,step) == 1 and step*(len(mod)-1) <= n
    b = [-1]*n
    for z in range(step):
        g = [(x+1)//2 for x in f[z::step]]
        for j,c in enumerate(divrem(g,mod)[1]):
            b[z+step*j] = 2*c-1
    assert diff_at_one(b,d) == diff_at_one(f,d)
    assert divrem(b,mod)[1] == divrem(f,mod)[1]
    return b


def check_replacement():
    tests = reflected = changed = nz = 0
    for p,D,step,k,extra in product([3,5,7,11], [1,2,3], [2,4,8], range(1,7), [0,1]):
        d=k+extra
        phi=[1]*p
        modulus=power(phi,D)
        tile=[1]
        for _ in range(k):
            tile=tile+[-x for x in tile]
        w=(step*(len(modulus)+d)+len(tile)-1)//len(tile)
        for t in (w*p, w*p+1):
            f=tile*t
            n=len(f)
            b=local_lift(f,p,D,d,step)
            sym=(-1)**k
            assert all(x%2 for x in b)
            # Reversal of the prescribed integer lift on the opposite half.
            half=f[:n//2]
            if len(half) < step*(len(modulus)-1+d):
                continue
            bh=local_lift(half,p,D,d,step)
            b=bh+[sym*x for x in bh[::-1]]
            assert divrem(f,modulus)[1] == divrem(b,modulus)[1]
            assert diff_at_one(b,d)==diff_at_one(f,d)
            assert all(x%2 for x in b)
            assert not any(diff_at_one(f,k)) and diff_at_one(f,k+1)[-1]
            r=int(t%p==0 and D>1)
            lower=power(phi,r)
            q,rem=divrem(b,lower)
            assert not any(rem)
            a=divrem(q,power(phi,D-r))[1]
            K=2**((step%3)+1)
            P=p**((d+p-2)//(p-1)+D)
            R=[(x+2*K*P)%(4*K*P)-2*K*P for x in a]
            y=mul(R,lower)
            assert len(y)<n
            delta=[x-u for x,u in zip(y,divrem(b,modulus)[1])]
            assert all(t%(4*K*P)==0 for t in delta)
            Q=invert([t//(4*K) for t in delta],modulus,d)
            z=[2*K*x for x in mul(power([1,-1],d),Q)]
            z+=[0]*(n-len(z))
            y+=[0]*(n-len(y))
            for paired in (False,True):
                T=[v+u+(sym*r0 if paired else u) for v,u,r0 in zip(b,z,z[::-1])]
                # Double before reversal and division. Averaging the reduced
                # representative need not be integral coefficient by coefficient.
                tar2=[2*v for v in y] if not paired else [v+sym*w0 for v,w0 in zip(y,y[::-1])]
                assert [2*x for x in divrem(T,modulus)[1]] == divrem(tar2,modulus)[1]
                assert diff_at_one(T,d)==diff_at_one(b,d)
                assert all(x%2 for x in T)
                assert not any(divrem(tar2,lower)[1])
                if paired:
                    assert T==[sym*x for x in T[::-1]]
                    reflected+=1
                tests+=1
                changed+=any(Q)
                nz+=int(bool(r))
    assert changed and nz
    print('integer replacements',tests,'paired',reflected,'changed',changed,'forced vanishing trials',nz)


def phase_control():
    # A pure 3-component on stride two. The global continuation has an extra
    # denominator at two even though its stride-two values have none.
    def finite(fun,i,h,d):
        return sum((-1)**(d-t)*comb(d,t)*fun(i+h*t) for t in range(d+1))
    seen = wrong = 0
    for m in (2,4,5,8,10):
        for a in range(3,10):
            d = 2*a+2
            def R(i):
                return F(i*(1,-1,0)[i%3],m*3**a)
            assert all(finite(R,i,m,d).denominator==1 for i in range(0,m*6,m))
            assert all(abs(R(i))<F(1,2) for i in range(0,m*(d+1),m))
            # The binomial polynomial interpolating R on the step is a phase.
            for j in range(2*d):
                assert (R(m*j)-sum(comb(j,t)*finite(R,0,m,t) for t in range(d)))%1==0
            for i in range(9):
                f = finite(R,i,1,d)
                assert m%f.denominator==0
                wrong += f.denominator>1
                seen += 1
    assert wrong
    print('extended differences',seen,'requiring extra factor',wrong)


def median_control():
    rng=Random(43516)
    ps=(2,3,5,7,11)
    def val(x,p):
        assert x
        v=0
        while x%p==0:
            x//=p
            v+=1
        return v
    def loss(S,p):
        return max(sum(val(x-y,p) for y in S if y!=x) for x in S)
    tries=0
    for _ in range(36):
        N=rng.randrange(20,140)
        d=rng.randrange(2,7)
        H=rng.sample(range(3*N),N)
        depth={p:{x:rng.randrange(0,7) for x in H} for p in ps}
        median={p:sorted(dep.values())[(N-1)//2] for p,dep in depth.items()}
        J={p:[x for x in H if depth[p][x]<=median[p]] for p in ps}
        for p in ps:
            if len(J[p])<2*d:
                continue
            # Choose a low-sum draw, trim the worse half.
            samples=[rng.sample(J[p],2*d) for _ in range(48)]
            def score(v):
                return sorted((sum(val(x-y,p) for y in v if y!=x),x) for x in v)
            w=min((score(v) for v in samples),key=lambda l:sum(t[0] for t in l))
            sites=[x for _,x in w[:d]]
            b=loss(sites,p)
            assert b*d<=sum(t for t,x in w)
            # Lagrange interpolation, deliberately p-incompatible denominators.
            for x in range(4):
                U=[F(1)]
                A=[F(0)]*d
                for c,t in enumerate(sites):
                    U=[F((-1)**c*(t-x+1))]
                    for y in sites:
                        if y!=t:
                            U=mul(U,[F(-y,t-y),F(1,t-y)])
                    A=[r+s for r,s in zip(A,U)]
                assert all(val(c.denominator,p)<=b for c in A)
                assert all(sum(a*t**i for i,a in enumerate(A))==(-1)**c*(t-x+1)
                           for c,t in enumerate(sites))
                tries+=1
    print('median valuations and interpolation',tries)


if __name__=='__main__':
    check_replacement()
    phase_control()
    median_control()
