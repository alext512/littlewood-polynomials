"""Part C. Prefixes, rounding, progression ownership and prescribed targets."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import comb, factorial, gcd, prod
from random import Random


def vp(x, p):
    assert x
    v = 0
    while x % p == 0:
        v += 1
        x //= p
    return v


def z(p, a):
    u = p.bit_length()-1
    return Q(2*a, u) if u < a else Q(1, 2**(u//a-1))


def spread(values, p, a, h, d):
    # Compare N*p^(r/a) by its a-th power.
    assert len(set(t % p**h for t in values)) == len(values)
    assert len(values)**a >= p**(2*h) and d**a < p**h
    scores = []
    for r in range(h+1):
        for label, ct in Counter(x % p**r for x in values).items():
            scores.append((ct**a * p**r, r, label))
    _, r, l = max(scores)
    assert r < h

    def key(x):
        return tuple(x//p**j % p for j in range(h))

    leaves = sorted((x for x in values if x % p**r == l), key=key)
    assert len(leaves)**a >= p**h
    take = [(leaves[i*len(leaves)//d]-l)//p**r for i in range(d)]
    assert len(set(take)) == d
    peak = max(vp(prod(u-v for u in take if u != v), p) for v in take)
    assert peak <= z(p, a)*d
    return r, peak


def digits():
    good = 0
    shifted = 0
    # Every subset meeting the size test on four binary digits.
    for mask in range(1 << 16):
        if mask.bit_count() >= 7:
            r, _ = spread([i for i in range(16) if mask >> i & 1], 2, 3, 4, 2)
            shifted += int(r != 0)
            good += 1
    # Independent deterministic subsets, d>1 and nontrivial shifts.
    rng = Random(2471)
    more = 0
    for p, a, h, d in [(2, 3, 10, 9), (3, 4, 8, 8), (5, 6, 8, 8), (17, 3, 3, 16)]:
        for i in range(32):
            depth = i % (1+h//4)
            count = 2
            while count**a < p**(2*h):
                count += 1
            base = rng.randrange(p**depth)
            leaves = rng.sample(range(p**(h-depth)), count+i)
            r, _ = spread([base+t*p**depth for t in leaves], p, a, h, d)
            assert r >= depth
            more += 1
            shifted += int(r != 0)
    print("prefixes exhaustive", good, "other trees", more, "nonempty prefixes", shifted)
    vals = [2+3**13*t for t in range(3**7)]
    r, peak = spread(vals, 3, 6, 20, 18)
    assert r == 13 and 13*17 > z(3, 6)*18
    print("common origin", r, "raw lower", 13*17, "scaled loss", peak, "budget", z(3, 6)*18)


def product_norm(p, exps):
    f = [1]
    for i, count in enumerate(exps, 1):
        for _ in range(count):
            old = f
            f = old+[0]*i
            for j, c in enumerate(old):
                f[i+j] -= c
    assert sum(f) == 0
    # No factor has a p-th or p^2-th root different from one.
    for q in (p, p*p):
        terms = [sum(f[i::q]) for i in range(q)]
        assert any(terms[j] != terms[j % (q//p)] for j in range(q))
    return sum(map(abs, f))


def rounded():
    cnt = strict = 0
    rng = Random(20923)
    for p in (5, 7, 11, 13, 17, 19, 23):
        den = comb(p, 2)
        full = product_norm(p, list(range(p-1, 0, -1)))
        assert full <= factorial(p)
        for H in {p, max(p, den//3), max(p, den//4)}:
            for _ in range(4):
                ns = [(2*H*(p-i)+rng.randrange(den))//den for i in range(1, p)]
                assert sum(ns) >= H
                u = product_norm(p, ns)
                cnt += 1
                strict += (u < full)
    assert strict
    print("rounded order and survival", cnt, "smaller norm than one whole determinant", strict)


def masks():
    # A sequence of failed tests has short incremental labels.
    # Compare with direct leaf memberships for overlapping accumulated masks.
    shifts = [2, 3, 5]
    base = prod(shifts)**3
    leaves = [0, 1, 2, 3, 4, 5, 9, 17, 18, 19, 20, 21, 22, 38, 45, 54, 80]
    examined = charged = overlaps = 0
    for order in product(shifts, repeat=3):
        live = set(leaves)
        parts = [(0, 1, live.copy())]
        for p in order:
            new = []
            for r, G, xs in parts:
                for y in xs:
                    assert y % G == r
                for a in range(p):
                    child = {y for y in xs if (y-r)//G % p == a}
                    if child:
                        new.append((r+G*a, G*p, child))
            parts = new
        selected = [(r, G) for r, G, xs in parts if len(xs) <= 2]
        selected += [(r, p) for p in shifts for r in range(p//2)]
        hits = {}
        for j, (r, G) in enumerate(selected):
            assert base % G == 0
            moved = {x for x in live if x % G == r}
            live -= moved
            for x in moved:
                hits[x] = j
            charged += len(moved)
        for x in leaves:
            expected = [j for j, (r, G) in enumerate(selected) if x % G == r]
            assert hits.get(x) == (expected[0] if expected else None)
            assert all((x+base*t) % G == x % G for r, G in selected for t in range(3))
            overlaps += len(expected) > 1
            examined += 1
    print("first ownership", examined, "moved", charged, "overlapping", overlaps)


def parameters():
    checks = 0
    for t in (100, 103, 180, 203, 381, 957):
        a = 1 << t
        for ell in (4*t, 5*t, 10*t):
            L = 1 << ell
            s = ell+1
            d = min(L*L//(a**4*s), L*L//a**5)
            J = 4*(L//(4*a))
            U = J//(2**15)
            A = (128*d+J-1)//J
            Bmin = max(1 << ((ell+3)//4), (2**15*d*s+J-1)//J)
            g = (Bmin-1).bit_length()
            B = 2**g
            assert B*a**3 <= 2**17*L and 128*A*s <= B
            assert s**16 <= L
            cost = Q()
            for j in range(1, g+1):
                y = 2**j
                H = (J*y+2**16*j-1)//(2**16*j)
                stages = g-j+24
                W = a*s*stages
                assert H >= y and H*2**stages >= d
                budget = 3*H*U+2*d*s+4*A*s*2**7*B+4*H*s*2**7*B+48*d*a*s*y//j
                assert 6*H*U + budget < H*J//8
                assert W*a*a < L
                cost += Q(4*3*W*16*y, j)
                checks += 1
            assert cost + Q(2**32*a*a*d, J) < 2**45*L//(a*a)
    print("bands at cutoffs", checks)


def target(P, n, pairs):
    weights = []
    for p in P:
        w = [0]*p
        for j in range(p):
            k = (n-1-j) % p
            if j < k and w.count(1) < pairs:
                w[j], w[k] = 1, -1
        assert w.count(1) == pairs
        weights.append(w)
    u = [(-1)**i+2*sum(w[i % len(w)] for w in weights) for i in range(n)]
    assert all(v % 2 for v in u) and u == [-v for v in u[::-1]]
    return [int(v > 0) for v in u]


def uniqueness():
    P, n, d = (3, 5), 30, 9
    assert all(p**d > n**(p-1) for p in [2, *P])
    X = target(P, n, 1)
    assert sum(X) == n//2
    T = tuple(sum(x*i**j for i, x in enumerate(X)) for j in range(d))

    def half(start):
        values = [tuple([0]*d)]
        for i in range(start, start+15):
            col = [i**j for j in range(d)]
            values += [tuple(a+b for a, b in zip(row, col)) for row in values]
        return values

    seen = Counter(half(0))
    cnt = sum(seen[tuple(t-b for t, b in zip(T, v))] for v in half(15))
    assert cnt == 1
    print("target", n, d, "solutions", cnt, "half lists", sum(seen.values()), T[:4])
    # At larger n, find a rational lower bound on the number of constant
    # progression pieces by charging site i the reciprocal of the longest
    # monochromatic progression containing i.
    P = (3, 5, 7, 11)
    n = 2*prod(P)
    d = 33
    assert all(p**d > n**(p-1) for p in [2, *P])
    X = target(P, n, 1)
    lengths = [1]*n
    for h in range(1, n):
        if n//h+1 <= min(lengths):
            break
        for i in range(n-h):
            if (i >= h and X[i] == X[i-h]) or X[i] != X[i+h]:
                continue
            j = i+h
            while j+h < n and X[j+h] == X[i]:
                j += h
            k = (j-i)//h+1
            for u in range(i, j+1, h):
                lengths[u] = max(k, lengths[u])
    bound = sum(Q(1, i) for i in lengths)
    print("target", n, d, "progression lower", -(-bound.numerator//bound.denominator),
          "longest", max(lengths))


if __name__ == "__main__":
    digits()
    rounded()
    masks()
    parameters()
    uniqueness()
