"""Independent finite checks of the indexed construction (Python 3.11+)."""
import sys
from itertools import permutations
from math import comb, factorial
from pathlib import Path
from random import Random

sys.path.insert(0,str(Path(__file__).resolve().parent))
import digits as dg
import lift as lf


def exact(a,k):
    b = tuple(a)
    for _ in range(k):
        assert sum(b)==0
        out = []
        u = 0
        for t in b[:-1]:
            u += t
            out.append(u)
        b = tuple(out)
    assert sum(b)
    return sum(b)


def stencil_check():
    # Worked address in section 7.
    v = dg.Seed(4)
    for copy in (0,1):
        pi = (1,0,2,3)
        y = v.encode((0,)*31,copy,pi)
        assert v.gapped(y)[1:-1]==(2,64,9,7,8,8,2,4,6,8,2+2*copy)+(2,)*19
        assert v.odd(3)==5 and v.value(3,y)==1
        assert v.decode(y,2)==((0,)*31,copy,pi,y)
    counts = [0]*5
    for k in (1,2,5,9):
        v = dg.Seed(k)
        T, R = v.T, v.R
        # Direct F2 quotient. No random access used for expected entries.
        m = T+1-len(R)
        bits = []
        live = [i for i,y in enumerate(R) if i and y%2]
        for j in range(m):
            bits.append((1+sum(bits[j-i] for i in live if i<=j))%2)
        assert v(0)==1
        assert exact(R,k+1) and sum(bits)
        sample = list(range(min(T,32)))+[T-h for h in range(1,len(R)+2)]
        sample += [i for i in range(0,T,max(1,T//117))]
        j0 = None
        for j in sample:
            s = sum(x*bits[j-i] for i,x in enumerate(R) if 0 <= j-i < m)
            assert v.odd(j)==s and s%2
            if abs(s)>1:
                j0 = j
            counts[0] += 1
        D, d, q = v.D, v.d, v.q
        # Interior and endpoint banks. Include exactly d-1 singletons.
        pairs = (D-(d-1))//2
        close = list(range(1,d))+[i//2+d for i in range(2*pairs)]
        assert len(close)==D
        rng = Random(k)
        rng.shuffle(close)
        ymax = max(close)
        examples = [(0,)*D, (q-1,)*D, tuple((x-1)*(q-1)//(ymax-1) for x in close)]
        for idx,y in enumerate(examples):
            assert len(v.good(y))<d
            copy = v.E-1 if idx == 2 else 0
            powers = [0]*(k+2)
            for pi in permutations(range(d)):
                target = v.encode(y,copy,pi)
                x = sum(u*q**i for i,u in enumerate(target))
                z = x
                coeff = dg.parity(pi)
                for i in range(k+2):
                    powers[i] += coeff
                    coeff *= z
                if pi==tuple(range(d)):
                    assert target==y
                    continue
                assert len(set(target))==D
                seen = target[d-1::-1]+target[d:]
                assert v.decode(seen,copy+1)==(y,copy,pi,target)
                assert v.decode(seen,copy) is None
                if j0 is not None and not copy:
                    expect = -dg.parity(pi)*(1 if v.odd(j0)>0 else -1)
                    assert v(x*T+j0)==expect
                    assert v.value(j0,seen)==-expect*dg.parity(target[:d])*dg.parity(seen[:d])
                    counts[2] += 1
                counts[1] += 1
            assert not any(powers)
            counts[3] += len(powers)
        # One nonaddressed orbit, mixing singleton positions and ties.
        y = tuple(i+1 if i%2 else 0 for i in range(D))
        pos = v.good(y)
        assert len(pos)==d
        moments = [0]*(k+2)
        for pi in permutations(range(d)):
            y1 = list(y)
            for i,j in enumerate(pos):
                y1[j] = y[pos[pi[i]]]
            a = v.value(j0 or 0, tuple(y1))
            x = dg.integer(y1,q)
            for i in range(k+2):
                moments[i] += a
                a *= x
        assert not any(moments)
        counts[4] += len(moments)
    print("seed sites, decoded, flipped, stencil and orbit zeros",*counts)


def standard_lift(v,T,beta):
    # Full short arrays for a check outside the large-length application.
    # This recomputes the signed starter, projection and rounding without
    # period lifting or the rational generating series used by Template.
    a = lf.Template(v,T,beta=beta)
    p = a.P
    r = len(v.R)-1
    h = (T-len(p)+2)//2
    z = []
    for j in range(h):
        z.append(1-sum(x*z[j-i] for i,x in enumerate(p) if 1<=i<=j))
    z += z[:T-len(p)+1-h][::-1]
    direct = list(lf.mul(p,z))
    for j,t in enumerate(a.change):
        direct[j] += t
    assert len(direct)==T
    assert all(x%2 and x==a.initial(j) for j,x in enumerate(direct))
    assert lf.mod(tuple(direct),v.R)==a.target
    def column(j):
        return lf.pad(lf.mod((0,)*j+(1,),v.R),r)
    V = [column(j) for j in range(T)]
    G = [[sum(x[i]*x[j] for x in V) for j in range(r)] for i in range(r)]
    assert G==lf.gram(T,v.R,v.T//(1<<(v.d**3).bit_length()))
    x = lf.pad(lf.divmod1(a.num,v.R)[1],r)
    dual = []
    for i,c in enumerate(x):
        dual.append(c-sum(dual[i-j]*v.R[j] for j in range(1,i+1)))
    W = tuple(sum(y*z for y,z in zip(col,dual)) for col in V)
    diff = tuple(z-a.den*t for z,t in zip(W,direct))
    Q = lf.pad(lf.div(diff,v.R),T-r)
    rnd = tuple((q+2*a.den)//(4*a.den) for q in Q)
    assert rnd == a.quotient(0,T-r)
    assert a.quotient(T-r,r)==(0,)*r
    p1 = lf.pad(lf.add(tuple(direct),lf.scale(lf.mul(rnd,v.R),4)),T)
    assert all(z==a.directed(j) for j,z in enumerate(p1))
    assert max(map(abs,p1))*a.den <= max(map(abs,W))+2*a.den*sum(map(abs,v.R))
    sym = [(x+y*a.sig)//2 for x,y in zip(p1,p1[::-1])]
    assert all(x%2 and z==a.sig*x for x,z in zip(sym,sym[::-1]))
    assert exact(sym,v.k)==exact(direct,v.k)==exact(p1,v.k)
    return max(map(abs,sym))<=1+2*v.E


def lifts():
    runs = 0
    outside = 0
    for k in range(1,8):
        v = dg.Seed(k)
        for switch in (0,1):
            beta = {q:switch*sum(v.d-1-j for j in range(q,v.d-1,q))
                    for q in range(2,v.d+1)}
            outside += not standard_lift(v,96,beta)
            runs += 1
    assert outside>0
    # A nonmonotone test of the integer reduction and mixed orders.
    rng = Random(87)
    tests = 0
    for k in (5,9,20,28):
        v = dg.Seed(k)
        d = v.d
        mu = {q:sum(d-1-j for j in range(q,d-1,q)) for q in range(2,d+1)}
        for w in (0,1,2):
            b = {q:(min(2,mu[q],w) if lf.base(q) else 0) for q in mu}
            P = lf.power(lf.one,k)
            for q in b:
                P = lf.mul(P,lf.power(lf.phi(q),b[q]))
            c = tuple(rng.getrandbits(450) for _ in range(len(v.R)-len(P)))
            old = lf.mul(c,P)
            u = lf.reduce_moments(old,v.R,P,b,d,k)
            assert all(x%4==0 for x in lf.add(u,lf.scale(old,-1)))
            assert 1 <= sum(lf.div(u,P)) <= 4
            for q in b:
                for i in range(b[q],mu[q]):
                    a = lf.mod(lf.taylor(u,i),lf.phi(q))
                    assert all(abs(x)<=2*lf.modulus(d,k,q,i) for x in a)
                    tests += 1
    print("short full lifts, outside height, Taylor reductions",runs,outside,tests)


def wrapping():
    class Tiny:
        def __init__(self,k):
            self.k = k
            self.F = 2**(k+1)
        def __call__(self,j):
            return (-1)**j.bit_count()
    size = 0
    for k in (1,2,3):
        v = Tiny(k)
        assert exact([v(i) for i in range(v.F)],k+1)
        w = [3*(-1)**i.bit_count() for i in range(2**k)]
        T = len(w)
        n = T*(1+v.F*(v.F-1))+2*v.F
        for flag in (False,True):
            rule = dg.Wrap(v,T,w.__getitem__,1,n,asymmetric=flag)
            a = tuple(rule(i) for i in range(n))
            assert set(a)=={-1,1}
            assert exact(w,k)==exact(a,k)
            assert (a==tuple((-1)**k*t for t in a[::-1])) == (not flag)
            size += n
    print("fully expanded toy sign slots",size)


def large():
    rng = Random(21)
    # A common length, and one with far less binary divisibility.
    N = factorial(4)*4096**250
    for k in range(1,5):
        n = N if k!=3 else N+4
        v = lf.signs(n,k)
        w = dg.Wrap(v.seed,v.T,v.odd,v.copies,n,True)
        assert v.T%2==0 and v.T<n
        j0 = n//2
        B = v.T//2
        F = v.seed.F
        tile = F-1
        sites = [0,n-1,j0-1,j0,j0+B-1,j0+B,j0+B*F*tile,
                 j0+B*F*tile+3,j0+B*F*(v.tiles)+B-1,j0+B+v.used]
        sites += [rng.randrange(n) for _ in range(3)]
        assert all(v(i)==(-1)**k*v(n-1-i) for i in sites)
        i = j0+B+v.used
        assert w(i)==v(i) and w(n-1-i)!=v(n-1-i)
        print("order, length bits, center bits, indexed signs",k,n.bit_length(),
              v.T.bit_length(),''.join('+' if v(i)>0 else '-' for i in sites))
    for k in range(1,65):
        for j in range(1,8):
            n = 2**j
            if n>k:
                r = lf.charge(n,k)
                assert lf.tau(r-1)<=n-1-k<lf.tau(r)
        for t in range(1,7):
            h = lf.root(3**k,t)
            assert (h-1)**t < 3**k <= h**t
    assert lf.charge(480,13)==8


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("enable assertions")
    stencil_check()
    lifts()
    wrapping()
    large()
