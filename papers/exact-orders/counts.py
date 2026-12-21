"""Part A. Residue counts, collisions, packing and decoding."""
from itertools import combinations, product
from math import gcd, prod


def counterexample():
    ms = [32, 27, 25, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]
    n = 480
    p = prod(ms)
    assert all(gcd(r, s) == 1 for r, s in combinations(ms, 2))
    s = 2 + sum(sum(i**j for i in range(n)).bit_length() for j in range(3))
    assert s == 54 and p > (1 << s) * (n-1)**2
    v = [1, -2, 1]
    for m in ms:
        a = [0]*(len(v)+m-1)
        for i, x in enumerate(v):
            for j in range(m):
                a[i+j] += x
        v = a
    assert len(v) == 442 and max(map(abs, v)) < p
    v += [0]*(n-len(v))
    assert [i for i in range(n) if v[i] < 0] == list(range(183, 259))
    assert all(sum(v[r::m]) == 0 for m in ms for r in range(m))
    x = [int(183 <= i <= 258) for i in range(n)]
    w = [p*t+y for t, y in zip(x, v)]
    assert all(0 <= z <= p for z in w)
    def moments(a):
        return [sum(t*i**j for i, t in enumerate(a)) for j in range(3)]
    y = [76, 16758, 3731716]
    assert moments(w) == [p*t for t in y]
    assert moments(x) == [76, 16758, 3731714]
    assert moments(v) == [0, 0, 2*p]
    assert moments([1, -2, 1]) == [0, 0, 2]
    prices = [(2*i-441)**2 - 5777 for i in range(n)]
    assert min(a*(1-2*t) for a, t in zip(prices, x)) == 152
    assert sum(a*t for a, t in zip(prices, v)) == 8*p
    assert 0 < 38 * sum(map(abs, v)) <= 2*p
    assert (sum(r*r*sum(x[r::7]) for r in range(7)) - y[2]) % 7 != 0
    print("three-moment control", n, "rank-free shortcut", s,
          "product", p, "moduli", len(ms), "absolute numerator", sum(map(abs, v)))


def collisions():
    n = 9
    h = n-1
    signed = bad = frac = 0
    for v in product((-1, 0, 1), repeat=n):
        a = sum(map(abs, v))
        # Actual signed residual v/2. All compatible primes, with independent bad tests.
        mprod = 1
        for m in [2, 3, 5, 7]:
            c = [sum(v[r::m]) for r in range(m)]
            if any(t % 2 for t in c):
                continue
            if any(c):
                bad += 1
                mprod *= m
            else:
                for j in range(4):
                    assert sum(t*i**j for i, t in enumerate(v)) % m == 0
        assert mprod**2 <= h**(a*(a-1))
        signed += 1
        # Absolute masses now in thirds, both signs assigned distinct nonzero masses.
        u = [t+1 for t in v]
        if not any(u) or sum(u) % 3:
            continue
        mass = sum(u)//3
        mods = [m for m in [2, 3, 5, 7] if all(sum(u[r::m]) % 3 == 0
                                                for r in range(m))]
        if not mods:
            continue
        assert prod(mods) <= h**(2*mass-1)
        frac += 1
    print("signed half-grid arrays", signed, "bad incidences", bad,
          "nonempty fractional thirds with an integral test", frac)


def dissociation():
    # Directly enumerate every set of at most ten sites on each of two curves.
    runs = maximal = identities = 0
    for col in (lambda i: (1, i), lambda i: (1, (2*i-9)**2)):
        cols = [col(i) for i in range(10)]
        independent = [0]
        for mask in range(1, 1024):
            ids = [i for i in range(10) if mask >> i & 1]
            sums = {(0, 0)}
            for i in ids:
                a, b = cols[i]
                sums |= {(x+a, y+b) for x, y in sums}
            if len(sums) == 1 << len(ids):
                independent.append(mask)
        spans = {}
        for d in independent[1:]:
            a = [v for i, v in enumerate(cols) if d >> i & 1]
            w = {(0, 0)}
            for x, y in a:
                w |= {(i+c*x, j+c*y) for i, j in w for c in (-1, 1)}
            spans[d] = sum((v in w) << i for i, v in enumerate(cols))
        for c in range(1, 1024):
            inside = [d for d in independent if d & ~c == 0]
            r = max(d.bit_count() for d in inside)
            for d in inside:
                if d.bit_count() == r:
                    assert not c & ~spans[d]
                    maximal += 1
                    identities += c.bit_count()
            runs += 1
    print("domains", runs, "maximum lists", maximal, "signed representations", identities)


def terminal():
    # Group sizes 3, 5, 2^50. Target counts 1, 2, 2^49.
    g = [3, 5, 2**50]
    q = [1, 2, 2**49]
    s = 2 + sum(a.bit_length() for a in g)
    b = 0
    for j in range(3):
        a = g[j:]
        r = len(a)
        R = 2**14*r*s**3
        cap = [min(t, z-t) for t, z in zip(q[j:], a)]
        assert sum(cap) > r*R
        rho = min(cap)
        # Uniform weight rho / product(a) on all transversals, load rho / z.
        assert all(rho <= x for x in cap)
        # Hitting price 1 on the first remaining group and 0 elsewhere.
        assert rho == cap[0]
        assert (rho >= R) == (r == 1)
        if r > 1:
            b += rho
        print("groups rank", r, "s", s, "rho", rho, "cutoff", R)
    assert b == 3
    # A product check for the Newton readback on three nonconsecutive sites.
    loc = [3, 1234567, 2**49+29]
    mod = []
    p = 2
    while prod(mod) <= (sum(g)-1)**(4*b):
        if all(p % x for x in mod):
            mod.append(p)
        p += 1
    data = [[sum(x % m == i for x in loc) for i in range(m)] for m in mod]
    t = []
    for j in range(1, b+1):
        a, d = 0, 1
        for m, row in zip(mod, data):
            y = sum(v*i**j for i, v in enumerate(row))
            a += d*(((y-a)*pow(d,-1,m)) % m)
            d *= m
        assert a == sum(x**j for x in loc)
        t.append(a)
    coef = [1]
    for j in range(1, b+1):
        z = -sum(coef[j-i]*t[i-1] for i in range(1, j+1))
        assert z % j == 0
        coef.append(z//j)
    for x in loc:
        assert sum(c*x**(b-i) for i, c in enumerate(coef)) == 0
    print("departure readback", len(mod), "primes through", mod[-1], "recovered", loc)


if __name__ == "__main__":
    counterexample()
    collisions()
    dissociation()
    terminal()
