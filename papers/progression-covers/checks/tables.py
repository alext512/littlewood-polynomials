"""Finite controls for transferring the product test and counting label lists."""
from collections import Counter
from itertools import product, permutations
from math import comb
from random import Random


def project(v, p):
    s = [0]*p
    for i, t in enumerate(v):
        s[i % p] += t
    return tuple(s)


def integral_moment(word, d, i, J, h):
    # Cell denominators have been cleared. The integral is over J cells
    # per original site, after the time argument is translated by h cells.
    v = [0]*d
    u = [0]*d
    for j, a in enumerate(word):
        r = (j+h) % d
        v[r] += a*((j+h+J)**(i+1)-(j+h)**(i+1))
        u[r] += a*(i+1)*J*(j+h)**i
    if d == 1:
        return v == u == [0]
    return len(set(x-y for x, y in zip(v, u))) == 1


def word_check():
    # Order-six control from rays.py, reciprocal_step.
    word = [1 if a == "+" else -1 for a in
            "++----+--+++++-++---++----++---++-+++++--+----++"]
    assert word == word[::-1]
    assert all(not sum(a*j**i for j, a in enumerate(word)) for i in range(6))
    assert sum(a*j**6 for j, a in enumerate(word))
    assert sum(a*(-1)**j for j, a in enumerate(word)) == 0
    slope = sum(a*j*(-1)**j for j, a in enumerate(word))
    # Separate integral example with a nonzero first target at -1.
    z = [(-1)**i * comb(6, i) for i in range(7)]
    stencil = [x+y for x, y in zip([0]+z, z+[0])]
    assert sum(a*j*(-1)**j for j, a in enumerate(stencil)) == -64
    checked = 0
    for w in (word, word + [-a for a in word], stencil):
        k = 6 + (len(w) == 96)
        for J in (10, 14, 30, 42, 70):
            y = len(w) + J
            # The compressed interval at the second length has y cells.
            for h in (0, J, 2*J, 6*J, 128*J):
                N = y if not h else len(w) + 2*h
                assert h+y <= N
                for d in (1, 2, 3, 5, 7):
                    if J % d:
                        continue
                    for i in range(k if d == 1 else 2 if d == 2 else 1):
                        assert integral_moment(w, d, i, J, h)
                        if d == 1:
                            assert not sum(a*(j+h)**i for j, a in enumerate(w))
                        checked += 1
    print("order 6 sign and stencil slopes", slope, -64, "cell moments", checked)


def invert(S, k):
    # Solve S = (z-1)^k G on the prime cycle, by integer differences.
    p = len(S)
    assert sum(S) == 0
    a = S
    for i in range(k):
        prev = 0
        b = []
        for v in a:
            prev -= v
            b.append(prev)
        if i+1 < k:
            t, r = divmod(sum(b), p)
            if r:
                return None
            b = [v-t for v in b]
        a = b
    return tuple(a)


def modtwo_quotient(n, k, p):
    a = [1]*n
    for _ in range(k):
        b = [0]*(len(a)-1)
        for i in range(len(b)-1, -1, -1):
            b[i] = a[i+1]
            a[i] ^= b[i]
        assert a[0] == 0
        a = b
    return project(a, p)


def same_class(x, y, mod=0):
    d = [v-w for v, w in zip(x, y)]
    return len(set(v % mod if mod else v for v in d)) <= 1


def reverse(x, grade, sign=1):
    return tuple(sign*x[(grade-i) % len(x)] for i in range(len(x)))


def histogram(p, k):
    n = 32
    r = (k-1) % (p-1) + 1
    d = p**((k-1)//(p-1))
    C = modtwo_quotient(n, k, p)
    e = [v % 2 for v in project([1]*n, p)]
    s = (-1)**k
    bucket = [Counter(), Counter()]
    seen = treated = 0
    witness = False
    for v in product(*(range(-4*p+a, 4*p+1, 2) for a in e[:-1])):
        a = v + (-sum(v),)
        if abs(a[-1]) > 4*p or max(a)-min(a) > 4*p:
            continue
        assert a[-1] % 2 == e[-1]
        seen += 1
        legal = all(not (sum(x*comb(i, j) for i, x in enumerate(a)) % p)
                    for j in range(1, r))
        G = invert([x*d for x in a], k)
        assert legal == (G is not None)
        if not legal:
            continue
        assert same_class(G, C, 2)
        mirrored = reverse(a, n-1, s) == a
        assert mirrored == same_class(reverse(G, n-1-k), G)
        key = tuple(sorted(a))
        bucket[0][key] += 1
        if mirrored:
            bucket[1][key] += 1
        if not witness and r > 1:
            for t in permutations(a):
                if all(x % 2 == u for x, u in zip(t, e)):
                    if invert([x*d for x in t], k) is None:
                        witness = True
                        break
        treated += 1
    return (p, k, seen, treated, len(bucket[0]),
            sum(bucket[1].values()), len(bucket[1]), int(witness))


def transpositions():
    rng = Random(49678)
    p, q, d = 7, 5, 4
    comparisons = 0
    for _ in range(100):
        v = [[[rng.randrange(-8, 9) for _ in range(d)] for _ in range(q)]
             for _ in range(p)]
        o = list(range(p))
        rng.shuffle(o)
        w = [v[i] for i in o]

        def stats(t):
            return ([sum(map(sum, row)) for row in t],
                    [sum(t[i][j][h]*h**l for i in range(p) for h in range(d))
                     for j in range(q) for l in range(6)])
        a, b = stats(v)
        c, f = stats(w)
        assert [a[i] for i in o] == c and b == f
        comparisons += len(b) + len(a)
    print("permuted marginals", comparisons)


if __name__ == "__main__":
    word_check()
    transpositions()
    print("p k domain legal multisets paired paired-multisets bad-permutation")
    for p, k in ((3, 3), (3, 4), (5, 6), (5, 7), (5, 8)):
        print(*histogram(p, k))
