"""Exact integer starter, bounded lift and single-sign interface.

Ascending coefficients. Degrees are polynomial in k, except that stretches
in the long template are indexed by their endpoints. No floating point.
Python 3.11+, standard library only.
"""
from fractions import Fraction
from functools import lru_cache
from math import comb, factorial, lcm

from digits import Seed, Wrap, parameters


def trim(v):
    j = len(v)
    while j and not v[j-1]:
        j -= 1
    return tuple(v[:j])


def pad(v, n):
    assert len(v) <= n
    return tuple(v)+(0,)*(n-len(v))


def add(a, b):
    r = len(b)-len(a)
    out = list(a)+[0]*max(r, 0)
    for i, t in enumerate(b):
        out[i] += t
    return trim(out)


def scale(a, c):
    return trim([c*x for x in a])


def shift(a, e):
    assert e >= 0
    return ((0,)*e+a) if a else ()


def mul(a, b):
    v = [0]*(len(a)+len(b))
    for j,x in enumerate(a):
        if x:
            for i,y in enumerate(b):
                v[i+j] += x*y
    return trim(v)


def divmod1(a, b):
    assert abs(b[-1]) == 1
    r = list(a)
    c = [0]*(len(a)-len(b)+1)
    for i in reversed(range(len(c))):
        x = r[i+len(b)-1]*b[-1]
        c[i] = x
        if x:
            for j,y in enumerate(b):
                r[i+j] -= x*y
    return trim(c), trim(r[:len(b)-1])


def div(a, b):
    x, r = divmod1(a, b)
    assert not r
    return x


def mod(a, b):
    return divmod1(a, b)[1]


def power(a, n):
    v = (1,)
    for _ in range(n):
        v = mul(v, a)
    return v


def taylor(a, h):
    return trim([comb(i,h)*a[i] for i in range(h,len(a))])


def xshort(n, m):
    assert n >= 0
    v = (1,)
    for b in bin(n)[2:]:
        v = mod(shift(mul(v,v), int(b)), m)
    return v


@lru_cache(maxsize=256)
def nilpotents(m, period):
    # Powers of X^period - 1 in the small quotient ring.
    a = add(xshort(period, m), (-1,))
    p = [(1,)]
    for _ in range(len(m)-1):
        nxt = mod(mul(p[-1],a),m)
        if not nxt:
            return tuple(p)
        p.append(nxt)
    raise ValueError("period misses a root")


def xp(n, m, period):
    b, r = divmod(n, period)
    u = ()
    c = 1
    for j,v in enumerate(nilpotents(m,period)):
        if j:
            c = c*(b+1-j)//j
        if not c:
            break
        u = add(u,scale(v,c))
    return mod(mul(u,xshort(r,m)), m)


one = (1,-1)


def geometric(n, m, period):
    z = xp(n, mul(one,m), period)
    return div(add((1,),scale(z,-1)),one)


def root(m, p):
    """Least positive integer S with S^p >= m. p may itself be huge."""
    if p >= m.bit_length():
        return 2 if m > 1 else 1
    lo = 0
    hi = 1 << ((m.bit_length()+p-1)//p)
    while hi-lo>1:
        a = (hi+lo)//2
        if a**p < m:
            lo = a
        else:
            hi = a
    return hi


def tau(b):
    ans = 0
    g = 1
    while g <= b:
        ans += b//g*g
        g *= 2
    return ans


def charge(n, k):
    e = (n & -n)-1-k
    if e < 0:
        raise ValueError("dyadic obstruction")
    lo, hi = 0, e+1
    while hi-lo>1:
        a = (lo+hi)//2
        if tau(a)>e:
            hi = a
        else:
            lo = a
    return hi


def base(q):
    # A prime power returns its prime. A mixed order returns zero.
    for i in range(2,q+1):
        if q%i == 0:
            while q%i == 0:
                q //= i
            return i if q == 1 else 0
    return 0


@lru_cache(maxsize=256)
def phi(q):
    v = (-1,)+(0,)*(q-1)+(1,)
    for i in range(1,q):
        if q%i==0:
            v = div(v, phi(i))
    return v


def threshold(n, k, d, E):
    # For r above k the dyadic term is at most 2.
    r = k if tau(k) <= (n & -n)-1-k else charge(n,k)
    S = max(E**10, root(2**k,r))
    for q in range(3,d+1,2):
        p = base(q)
        if p and n%q:
            S = max(S,root(p**k, len(phi(q))-1))
    return S


def forced(k, d, S):
    beta = {}
    for q in range(2,d+1):
        p = base(q)
        z = 0
        if p:
            a = S**(len(phi(q))-1)
            b = p**k
            r = a
            while r < b:
                z += 1
                r *= a
        beta[q] = z
    return beta


def solve(M, b):
    """Exact fraction-free elimination, common denominator on return."""
    n = len(b)
    rows = [list(v)+[x] for v,x in zip(M,b,strict=True)]
    prev = 1
    for j in range(n):
        i = next(i for i in range(j,n) if rows[i][j])
        rows[i], rows[j] = rows[j], rows[i]
        p = rows[j][j]
        for i in range(j+1,n):
            a = rows[i][j]
            for t in range(j+1,n+1):
                y,r = divmod(p*rows[i][t]-a*rows[j][t],prev)
                assert not r
                rows[i][t] = y
        prev = p
    v = [Fraction(0)]*n
    for i in reversed(range(n)):
        v[i] = (Fraction(rows[i][-1])-sum(rows[i][j]*v[j]
                for j in range(i+1,n)))/rows[i][i]
    den = lcm(*(x.denominator for x in v))
    return tuple(int(x*den) for x in v), den


def times_matrix(a,m):
    r = len(m)-1
    return list(zip(*(pad(mod(shift(a,i),m),r) for i in range(r))))


def prod(M,V):
    return [[sum(a*b for a,b in zip(row,col,strict=True))
             for col in zip(*V)] for row in M]


def join(W,M,V):
    return [[a+b for a,b in zip(u,v)] for u,v in
            zip(W, prod(prod(M,V),list(zip(*M))))]


def short_gram(n,m):
    r = len(m)-1
    M = times_matrix((1,),m)
    V = [[0]*r for _ in range(r)]
    X = times_matrix((0,1),m)
    for bit in bin(n)[2:]:
        V = join(V,M,V)
        M = prod(M,M)
        if bit == '1':
            V = [[v+M[i][0]*M[j][0] for j,v in enumerate(row)]
                 for i,row in enumerate(V)]
            M = prod(M,X)
    return V,M


def gram(n,m,period):
    """G(n) by interpolation in the number of full periods."""
    b, r = divmod(n, period)
    if b < 2*len(m):
        return short_gram(n,m)[0]
    G,M = short_gram(period,m)
    V = short_gram(r,m)[0]
    s = 2*(len(m)-1)
    out = [[0]*(len(m)-1) for _ in range(len(m)-1)]
    for i in range(s):
        w = (-1)**(s-1-i)*comb(b,i)*comb(b-i-1,s-1-i)
        for t,row in enumerate(V):
            for j,v in enumerate(row):
                out[t][j] += w*v
        V = join(G,M,V)
    return out


def modulus(d,k,q,i):
    a = base(q)
    j = q
    v = 1
    if a:
        while j*a <= d:
            j *= a
        f = len(phi(q))-1
        v = a**((k+f)//f)
    return j**d * factorial(d)**(i+1) * v


def reduce_moments(u, R, P, beta, d, k):
    """Returns the remainder of an odd lift of exact order k."""
    c = sum(div(u,P))
    u = add(u,scale(P,(c-1)%4+1-c))
    assert 1 <= sum(div(u,P)) <= 4
    H = mul(P,one)
    mult = {q:sum(d-1-j for j in range(q,d-1,q)) for q in beta}
    assert all(0 <= beta[q] <= mult[q] for q in beta)
    for i in range(max(mult.values())):
        for q in beta:
            if not beta[q] <= i < mult[q]:
                continue
            b = phi(q)
            D = modulus(d,k,q,i)
            v = pad(mod(taylor(u,i),b), len(b)-1)
            w = tuple(-D*((x+2*D)//(4*D)) for x in v)
            if any(w):
                M = times_matrix(mod(taylor(H,i),b),b)
                z,den = solve(M,w)
                assert den == 1
                u = add(u,scale(mul(H,z),4))
                assert max(map(abs,mod(taylor(u,i),b)),default=0) <= 2*D
            H = mul(H,b)
    assert H==R and len(u)<len(R)
    return u


def stream(v,m,j,size,period):
    """size consecutive coefficients of v/m from degree j (zeros below 0)."""
    assert len(v)<len(m) and abs(m[0])==1
    if j<0:
        yield from [0]*min(size,-j)
        size += j
        j = 0
    if size<=0:
        return
    if j:
        v = mod(mul(v,xp(-j,m,period)),m)
    for _ in range(size):
        a = v[0]*m[0] if v else 0
        yield a
        v = add(v,scale(m,-a))[1:]


class Template:
    """Mirrored odd integer coefficients. Query on demand."""

    def __init__(self, seed,T,S=None,beta=None):
        d = seed.d
        self.k, self.E = k, E = seed.k, seed.E
        self.T = T
        self.sig = sig = (-1)**k
        self.R = R = seed.R
        self.period = period = factorial(d)
        if beta is None:
            beta = forced(k,d,S)
        self.beta = dict(beta)
        P = power(one,k)
        for q in beta:
            P = mul(P,power(phi(q),beta[q]))
        self.P = P
        z = len(P)-1
        assert T >= len(R) and not T%2
        # A0 is a mirrored pair of U_l - X^l b_l.
        self.left = L = (T-z+1)//2
        self.right = J = T-z-L
        def tail(h):
            return mod(mul(xp(-h,P,period),geometric(h,P,period)),P)
        self.middle = middle = add(scale(tail(L),-1),
                                scale(pad(tail(J),z)[::-1],-sig))
        assert all(m%2 for m in pad(middle,z))
        # Remainder of the starter, corrected in low degrees.
        a = geometric(L,R,period)
        b = mod(mul(xp(L,R,period),middle),R)
        c = mod(mul(xp(T-J,R,period),geometric(J,R,period)),R)
        old = add(add(a,b),scale(c,sig))
        self.target = u = reduce_moments(old,R,P,beta,d,k)
        self.change = add(u,scale(old,-1))
        assert all(x%4==0 for x in self.change)
        # Least Euclidean norm through the small Gram matrix.
        coeff,self.den = solve(gram(T,R,period),pad(u,len(R)-1))
        self.num = trim(mul(R, coeff)[:len(R)-1])
        self.terms = ((0,(1,),mul(one,R)), (L,(-1,),mul(one,R)),
                      (L,middle,R), (T-J,(sig,),mul(one,R)),
                      (T,(-sig,),mul(one,R)), (0,self.change,R))

    def initial(self,j):
        a = (self.change[j] if j<len(self.change) else 0)
        if j<self.left:
            return a+1
        if j>=self.T-self.right:
            return a+self.sig
        return a+self.middle[j-self.left]

    def quotient(self,j,size):
        # Coefficients of (W-A)/(4R), individually rounded half upward.
        out = list(stream(self.num,mul(self.R,self.R),j,size,self.period))
        for t,v,m in self.terms:
            if v and t<j+size:
                for i,x in enumerate(stream(v,m,j-t,size,self.period)):
                    out[i] -= self.den*x
        return tuple((x+2*self.den)//(4*self.den) for x in out)

    def directed(self,j):
        R = self.R
        z = self.quotient(j+1-len(R),len(R))
        return self.initial(j)+4*sum(x*y for x,y in zip(R,z[::-1]))

    @lru_cache(maxsize=256)
    def __call__(self,j):
        if not 0 <= j < self.T:
            raise IndexError(j)
        x = self.directed(j)+self.sig*self.directed(self.T-1-j)
        assert x%4 == 2 and abs(x) <= 2+4*self.E
        return x//2


def signs(n,k,asymmetric=False):
    """Callable indexed exact-order sign rule under the sufficient test."""
    d,E = parameters(k)
    S = threshold(n,k,d,E)
    if n < E**240*S:
        raise ValueError("outside the sufficient test")
    v = Seed(k)
    low = E**20*S
    T = low+(n-low)%(2*v.F)
    center = Template(v,T,S)
    return Wrap(v,T,center,E,n,asymmetric)
