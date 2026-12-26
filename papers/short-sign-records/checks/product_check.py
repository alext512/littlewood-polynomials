"""Product real oracle and unwrapped CRT moment controls. Stdlib, no numerical dependencies."""

from fractions import Fraction as Fr
from collections import Counter, defaultdict
from itertools import product
from math import prod, comb, gcd, lcm
from random import Random
import hashlib


def sign(x):
    return 1 if x >= 0 else -1


def cv(a, b):
    t = Counter()
    for x, s in a.items():
        for y, u in b.items():
            t[x + y] += s * u
    return t


def score_dp(c, w):
    h = [Counter(row) for row in w]
    A = Counter({c: 1})
    for b in h:
        A = cv(A, b)
    tot = sum(sign(x) * v for x, v in A.items())
    body = []
    for i, wi in enumerate(w):
        A = Counter({c: 1})
        for l, b in enumerate(h):
            if l != i:
                A = cv(A, b)
        body.append([sum(sign(x + z) * v for x, v in A.items()) for z in wi])
    return tot, body


def score_direct(c, w):
    dims = list(map(len, w))
    A = [[0] * s for s in dims]
    tot = 0
    for a in product(*(range(v) for v in dims)):
        v = sign(c + sum(row[z] for row, z in zip(w, a)))
        tot += v
        for row, z in zip(A, a):
            row[z] += v
    return tot, A


def primitive(v, p):
    k = len(v) // p
    red = [sum(v[i::k]) for i in range(k)]
    return [p * x - red[i % k] for i, x in enumerate(v)]


def projector():
    # Confirm the direct covariance on all coordinates of the three active chains.
    Q = (8, 9, 5)
    R = prod(Q)
    Vs = []
    for p, s in [(1, 1), (2, 2), (2, 4), (2, 8), (3, 3), (3, 9), (5, 5)]:
        for i in range(s):
            f = [1] if s == 1 else primitive([int(a == i) for a in range(s)], p)
            Vs.append((s, i, p, [f[t % s] for t in range(R)]))
    for s, i, p, v in Vs:
        for t, j, q, w in Vs:
            z = sum(x * y for x, y in zip(v, w))
            assert z == (0 if s != t else p * v[j] * R // s)
    print("projector", len(Vs) ** 2, "integer covariances")


def oracle():
    # Stationary, folded and time-dependent dual tests. We use 3 equal time cells, degrees 0,1,2.
    rng = Random(20261226)
    Q = (4, 9, 5, 7)
    R = prod(Q)
    worst = Fr()
    for it in range(24):
        coeff = [[[rng.randint(-50, 50) for i in range(q)] for q in Q] for j in range(3)]
        const = [rng.randint(-31, 31) for j in range(3)]
        for t in range(3):
            f = (9, 6 * (t - 1), [2, -4, 2][t])  # 9 times exact means of 1, 2y-1, 6y^2-6y+1
            c = sum(a * b for a, b in zip(f, const))
            w = [
                [sum(f[j] * coeff[j][i][u] for j in range(3)) for u in range(q)]
                for i, q in enumerate(Q)
            ]
            grid = 7
            C = round(Fr(c, grid))
            W = [[round(Fr(x, grid)) for x in row] for row in w]
            count, vals = score_dp(C, W)
            assert (count, vals) == score_direct(C, W)
            unrounded = score_dp(c, w)
            a = c * count + sum(x * y for row, r in zip(w, vals) for x, y in zip(row, r))
            b = c * unrounded[0] + sum(
                x * y for row, r in zip(w, unrounded[1]) for x, y in zip(row, r)
            )
            brute = sum(abs(c + sum(row[i % len(row)] for row in w)) for i in range(R))
            assert b == brute and 0 <= b - a <= R * (len(Q) + 1) * grid
            worst = max(worst, Fr(b - a, R))
            for n in (1799, 4206):
                for sig in (-1, 1):
                    reflected = score_dp(
                        C, [[v[(n - 1 - i) % len(v)] for i in range(len(v))] for v in W]
                    )
                    assert reflected[0] == count
                    for row, r in zip(reflected[1], vals):
                        assert [sig * x for x in row] == [
                            sig * r[(n - 1 - i) % len(r)] for i in range(len(r))
                        ]
    print(
        "scores",
        24 * 3,
        "cells",
        R,
        "labels per cell max average loss",
        worst,
        "bound",
        grid * (len(Q) + 1),
    )


def gram4():
    # Check an actual promised test, using two coordinates plus mean. Convex combination returns a known interior vector.
    # Objective in integers times 5*2^8. Exact rational updates with an unreduced common denominator.
    Q = (3, 5)
    m = prod(Q)
    basis = [(0, 0)] + [(s, j) for s in Q for j in range(s)]

    def test(b, epsden, steps):
        dim = len(b)
        unit = 1280 * m
        x = [0] * dim
        den = 1
        for it in range(steps + 1):
            w = [u * den - v for u, v in zip(b, x)]
            dist = sum(z * z for z in w)
            if dist * epsden**2 <= unit**2 * den**2:
                return True, it
            k = 1
            vals = []
            for q in Q:
                r = w[k : k + q]
                k += q
                assert sum(r) == 0
                vals.append(r)
            c, rows = score_dp(w[0], vals)
            a = [960 * c] + [960 * (q * y - c) // q for q, row in zip(Q, rows) for y in row]
            assert all(960 * (q * y - c) % q == 0 for q, row in zip(Q, rows) for y in row)
            # Exact line search accelerated on this tiny control, choosing the best dyadic step.
            y = [den * t - u for t, u in zip(a, x)]
            V = sum(z * z for z in y)
            dot = sum(p * q for p, q in zip(w, y))
            if dot <= 0:
                break
            num = max(1, min(65536, (dot * 65536 + V // 2) // V))
            x = [u * 65536 + num * t for u, t in zip(x, y)]
            den *= 65536
        return False, it

    t = [0] + [800 * z for z in (2, -1, -1, 1, -1, 1, -1, 0)]
    a = test(t, 128, 500)
    b = test([1280 * m] + [0] * 8, 128, 500)
    assert a[0] and not b[0]
    print("two coordinate iterations", a, "unit target fails smaller cap", b)


# A monomial tuple here stores absolute powers 0,1,2 on a residue class. This avoids dependence on a power-basis solver.
def mul(x, y):
    a, b, c = x
    d, e, f = y
    return a * d, a * e + b * d, a * f + 2 * b * e + c * d


def node_add(out, k, c):
    a, b, e = out.get(k, (0, 0, 0))
    u, v, w = c
    out[k] = a + u, b + v, e + w


def powersum(a, b, stride=1):
    m = max(0, (b - a + stride - 1) // stride)
    s = m * (m - 1) // 2
    return (
        m,
        m * a + s * stride,
        m * a * a + 2 * a * stride * s + stride**2 * m * (m - 1) * (2 * m - 1) // 6,
    )


def labels_dp(Q, c, w, s):
    R = prod(Q)
    A = {(c, 0): (1, 0, 0)}
    for q, row in zip(Q, w):
        B = {}
        b = R // q
        u = pow(b, -1, q)
        for i, z in enumerate(row):
            h = b * (i * u % q)
            for (v, r), m in A.items():
                node_add(B, (v + z, (r + h) % s), mul(m, (1, h, h * h)))
        A = B
    out = {}
    cnt = 0
    for (x, r), m in A.items():
        cnt += m[0]
        if x < 0:
            node_add(out, r, m)
    assert cnt == R
    return out


def rect(Q, c, w, s, l, h):
    R = prod(Q)
    A = (l + R - 1) // R
    B = (h + R - 1) // R - len(Q)
    inp = labels_dp(Q, c, w, s)
    out = {}
    for i in range(s):
        node_add(out, i, powersum(l + (i - l) % s, h, s))
        r = A + (i - A) % s
        if r < B:
            v = powersum(r * R, B * R, s * R)
            for j, m in inp.items():
                node_add(out, (j + r * R) % s, tuple(-2 * x for x in mul(v, m)))
    return out


def direct(Q, c, w, s, l, h):
    # Recover the unwrapped digits from a literal index rather than from product assignments.
    R = prod(Q)
    v = {}
    inv = [(R // q, pow(R // q, -1, q)) for q in Q]
    for i in range(l, h):
        u = sum((i * c0 % q) * b for (b, c0), q in zip(inv, Q))
        j = i - u
        assert j % R == 0
        z = 1 if (j < l or j + len(Q) * R >= h) else sign(c + sum(r[i % len(r)] for r in w))
        node_add(v, i % s, (z, z * i, z * i * i))
    return {i: v.get(i, (0, 0, 0)) for i in range(s)}


def exact():
    rng = Random(1381)
    calls = 0
    for Q in ((), (4,), (4, 9, 5), (8, 9, 5, 7)):
        R = prod(Q)
        w = [[rng.randint(-7, 7) for j in range(q)] for q in Q]
        for s in (1, 2, 3, 4, 5, 6, 7, 9, 11, 15):
            for l, h in [(0, 1), (17, 19), (23, 23 + R * 2 + 5), (5, 31 + R * 8)]:
                assert rect(Q, -3, w, s, l, h) == direct(Q, -3, w, s, l, h)
                calls += 1
    print("complete index summation checks", calls)


def huge():
    Q = (16, 27, 25, 49, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61)
    R = prod(Q)
    w = [[((i**2 + 2 * i) % 5) - 2 for i in range(q)] for q in Q]
    c = 1
    t, v = score_dp(c, w)
    assert all(sum(a) == t for a in v)
    l = 2**164 + 109
    h = l + 2**180 + 234
    u = rect(Q, c, w, 7, l, h)
    j = rect(Q, c, w, 11, l, h)
    z = rect(Q, c, w, 1, l, h)
    assert (
        z[0] == tuple(sum(g) for g in zip(*u.values())) == tuple(sum(g) for g in zip(*j.values()))
    )
    A = (l + R - 1) // R
    B = (h + R - 1) // R - len(Q)
    assert z[0][0] == (B - A) * t + (h - l - (B - A) * R)
    assert all(
        j[x][0] == (B - A) * v[4][x] + powersum(l + (x - l) % 11, h, 11)[0] - (B - A) * (R // 11)
        for x in range(11)
    )
    print(
        "huge labels",
        R,
        "period bits",
        R.bit_length(),
        "site bits",
        h.bit_length(),
        "score",
        t,
        "digest",
        hashlib.sha256(str((sorted(u.items()), sorted(j.items()))).encode()).hexdigest(),
    )


if __name__ == "__main__":
    projector()
    oracle()
    gram4()
    exact()
    huge()
