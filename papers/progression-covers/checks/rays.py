"""Finite controls for the arithmetic rays. CPython 3, standard library.
The reduced prices exercise the residue rule, never the asymptotic sign theorem.
"""
from fractions import Fraction as Q
from itertools import product
from math import comb, gcd, isqrt, prod


def divrem(a, b):
    assert b[-1] == 1
    r = list(a)
    out = [0] * (len(r) - len(b) + 1)
    for i in reversed(range(len(out))):
        out[i] = r[i+len(b)-1]
        for j, v in enumerate(b):
            r[i+j] -= out[i] * v
    return out, r[:len(b)-1]


def mul(a, b):
    r = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i+j] += x*y
    return r


def quotient(a, b):
    d, r = divrem(a, b)
    assert not any(r)
    return d


def reciprocal_step():
    word = "++----+--+++++-++---++----++---++-+++++--+----++"
    f = [1 if x == '+' else -1 for x in word]
    assert len(f) == 48 and f == f[::-1]
    k = 6
    new = [(-1)**i * comb(k, i) for i in range(k+1)]
    old = mul(new, [1, 1])
    g = quotient(f, old)
    assert g == g[::-1] and sum(g)
    v = [1]*8
    pv = mul(new, v)
    # 2^6 lies strictly between 48 and 80. The multiplicity at -1 drops by one.
    assert 48 < 2**k < 80 and 48*48//2 > 2**k
    assert quotient(f, new) == mul(g, [1, 1])
    for h in (16, 32, 48, 96, 512):
        n = len(f)+2*h
        # Work modulo two by exponent reduction of the ordinary monic remainders.
        assert not any(x % 2 for x in divrem([1]*h, pv)[1])
        q, r = divrem([1]*n, new)
        assert not any(x % 2 for x in r)
        target = [0]*h + mul(g, [1, 1]) + [0]*h
        assert target == target[::-1] and len(target) == n-k
        assert not any(x % 2 for x in divrem([x-y for x, y in zip(q, target)], v)[1])
        assert mul(target, new) == [0]*h + f + [0]*h
    assert any(x % 2 for x in divrem([1]*8, pv)[1])
    print("order 6, length 48, exact leading power moment",
          sum(i**k*x for i, x in enumerate(f)))
    print("5 cross-length quotient, parity and grade checks. Stride 8 misses short-list parity.")


def choose(prices, x, small=4):
    # All labels are odd primes and prices are powers of two.
    # Work in powers 2^i, E = 2, small period = 4, U = 2^128.
    def w(y):
        return small * prod(p for p, b in prices.items() if b >= y)

    y0 = min(range(1, 129), key=lambda y: max(w(y), 2**y))
    assert y0 < x
    # Ties in the minimization go to smaller y in the finite rule.
    M = 2**x
    e = 2
    forced = prod(p for p, b in prices.items() if b > x+1)
    cap = x-1
    band = {p: b for p, b in prices.items() if y0 <= b <= cap}
    rows = []
    for p0 in [None, *band]:
        u = 0 if not p0 else band[p0]
        F = forced*prod(p for p, b in band.items() if b > u)
        if p0:
            J = small*prod(p for p,b in prices.items() if cap < b <= x+1 or u-1 < b <= u)
            assert e**10*J*2**u <= M
            good = [y for y in range(1, x+1) if e**10*J*2**y <= 2**u]
            assert good
            options = [(y, Q(2**(2*y)*J*J, M)) for y in good]
        else:
            options = [(y0, 2**y0)]
        def step(y, H):
            W = w(y)
            return 2*e**20*W*max(1, -(-H//W))
        y, H = min(options, key=lambda a: step(*a))
        d = step(y, H)
        W = w(y)
        assert d % F == d % (2*W) == 0
        assert d//2 >= e**20*max(W, H)
        if p0:
            assert d % p0 == 0 and y < u
        # Enumerate one period of the actual membership condition.
        period = F*(p0 or 1)
        count = sum(1 for j in range(0, period, F) if not p0 or j % p0 != 0)
        assert count*(d//period) <= d//F
        rows.append((p0, F, d, y))
    both = 0
    for bits in product([0, 1], repeat=len(prices)):
        # CRT constructs one integer per possible divisibility pattern.
        n = 0
        mod = 1
        for p, b in zip(prices, bits):
            n += mod*((b-n)*pow(mod, -1, p) % p)
            mod *= p
        n += mod*(-((n-M)//mod))
        assert M <= n < 2*M
        if n % forced:
            continue
        def query(n):
            return max((p for p in band if n % p), key=band.get, default=None)
        a = query(n)
        row, = [r for r in rows if r[0] == a]
        _, F, d, y = row
        assert n % F == 0
        for j in [1, 3, 10**50+7]:
            nxt = n+j*d
            assert nxt % F == 0 and query(nxt) == a
            assert all((n % p == nxt % p) for p,b in prices.items() if b >= y)
            both += 1
    print("reduced schedules, dyadic cutoff", y0, "rows", len(rows), "pair tests", both)
    assert any(p and d//2 < 2**(10+y) for p,F,d,y in rows)
    print("variation genuinely cheaper than direct jump at its chosen cutoff")


def exponent():
    m = 10**12
    j = isqrt(17*m*m)
    a, b = Q(m+j, 8*m), Q(m+j+1, 8*m)
    assert 4*a*a-a < 1 < 4*b*b-b
    assert Q(23811819,10**8)**2 < (1-b)**2*(2-1/a)
    assert (1-a)**2*(2-1/b) < Q(23811820,10**8)**2
    # Parametrize the two axes by y = u/t, so t=y/(2y^2-1).
    count = 0
    for i in range(1000, 24001):
        y = Q(i, 1000)
        t = y/(2*y*y-1)
        u = t*y
        assert t*t == u*(2*u-1) and 1/y == 2*y-1/t
        assert 0 <= 1/y - t < Q(239, 1000)
        count += 1
    print("0.23811819 < c < 0.23811820, exact intersections", count)


if __name__ == "__main__":
    reciprocal_step()
    choose({3:102, 5:70, 7:56, 11:52, 13:47, 17:8, 19:6}, 100)
    exponent()
