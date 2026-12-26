"""An explicit, compressed, ordinary and folded sign construction at 24*11^e.
Uses an actual bounded sparse correction, checked after construction, instead of asymptotic size assumptions.
"""

import sys, random, math, hashlib
from pathlib import Path
from fractions import Fraction as R
from functools import lru_cache
from bisect import bisect_left

sys.path.insert(0, str(Path(__file__).parent.resolve()))
import product_check as dp


def plus(a, b):
    return tuple(x + y for x, y in zip(a, b))


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b))


def scale(c, a):
    return tuple(c * x for x in a)


zero = (0,) * 9


def site(x):
    return tuple(int(i == x % 6) for i in range(6)) + (
        (x if not x % 2 else 0),
        (x if x % 2 else 0),
        x * x,
    )


def linear(v):
    return v[6] + v[7]


def base(c, f=1):
    m = zero
    for i, x in enumerate(c):
        m = plus(m, scale(x, site(i * f)))
    return m


def nearest(m, f):
    """Exact 9-column inverse, with nearest-even ties and separate check of integral image."""
    a = [m[(i * f) % 6] for i in range(6)]
    u = base(a)
    s = R(R(m[6], f) - u[6], 6)
    b = R(R(m[7], f) - u[7], 6)
    c = (R(m[8], f * f) - u[8] - 36 * s - 48 * b) / 24
    z = [s - c, b, c]
    for i, r in enumerate(z):
        a[i] -= r
    a += z
    assert base(a, f) == m
    return tuple(map(round, a))


def atoms(q, e):
    return [(u, i, i * q**u) for u in range(e + 1) for i in range(9)]


def reduce_scales(v, q, e):
    m = v
    out = []
    for i in range(e + 1):
        f = q**i
        n = zero if i == e else base(nearest(v, f * q), f * q)
        raw = sub(m, n)
        a = nearest(raw, f)
        assert base(a, f) == raw
        out.extend(a)
        m = n
    assert m == zero
    return out


# F=(1-X)(1-X^2)(1-X^6), so the test space is exactly 6 sums, two linear terms by parity, one quadratic.
L = (1, -1, -1, 1, 0, 0, -1, 1, 1, -1)


def slots(e, C, W):
    tracks = []
    occupied = []
    for u, i, j in atoms(11, e):
        b = W // 27 + 1
        while True:
            assert b < W // 18
            boxes = [(j + a * b, j + a * (b + 2 * C - 1), a) for a in range(1, 10) if L[a]]
            bad = []
            for l, h, a in boxes:
                k = bisect_left(occupied, (h + 1,))
                if k and occupied[k - 1][1] >= l:
                    bad.append((occupied[k - 1][1] - j) // a + 1)
            if not bad:
                break
            b = max(bad)
        assert all(r < s for (_, r, _), (s, _, _) in zip(boxes, boxes[1:]))
        occupied = sorted(occupied + [(x, y) for x, y, a in boxes])
        assert all(r < s for (_, r), (s, _) in zip(occupied, occupied[1:]))
        tracks.append((j, b))
    return tracks


def moment_rows(t):
    y = [0] * 9
    for r, (a, b, c) in t.items():
        y[r] += a
        y[6 + r % 2] += b
        y[8] += c
    return tuple(y)


def alternating(i):
    return 1 - 2 * ((i // 128) % 2)


def square_ap(j, a, C):
    # Evaluate alternating(i) on i=j+a*h, 0<=h<C, by its joint period with 6.
    P = math.lcm(256, 6) // math.gcd(a, math.lcm(6, 256))
    t = {}
    for m in range(min(P, C)):
        z = j + a * m
        dp.node_add(t, z % 6, scale(alternating(z), dp.powersum(z, j + a * C, a * P)))
    return moment_rows(t)


def uniform_ap(j, a, C):
    t = {}
    for m in range(min(6, C)):
        z = j + a * m
        dp.node_add(t, z % 6, dp.powersum(z, j + a * C, 6 * a))
    return moment_rows(t)


def controls():
    rng = random.Random(92173)
    for it in range(90):
        a = rng.randrange(1, 10)
        j = rng.randrange(100)
        C = rng.randrange(900)
        t = u = zero
        for z in range(j, j + a * C, a):
            t = plus(t, site(z))
            u = plus(u, scale(alternating(z), site(z)))
        assert square_ap(j, a, C) == u and uniform_ap(j, a, C) == t
        assert base(L, a) == zero
    # Folded image rounding when the desired small half-vector need not be integral.
    for n in (100, 244, 10**18 + 100):
        for sig in (-1, 1):

            def rev(v):
                return (
                    tuple(v[(n - 1 - i) % 6] for i in range(6))
                    + tuple((n - 1) * sum(v[i:6:2]) - v[6 + i] for i in (1, 0))
                    + ((n - 1) ** 2 * sum(v[:6]) - 2 * (n - 1) * linear(v) + v[8],)
                )

            def T(v):
                return plus(v, scale(sig, rev(v)))

            for _ in range(31):
                h = base([rng.randint(-n, n) for i in range(9)])
                a = [R(rng.randint(-51, 50), 13) for i in range(9)]
                k = n // 2 - 9

                def lift(coeff):
                    t = zero
                    for i, x in enumerate(coeff):
                        t = plus(t, scale(x, site(k + i)))
                    return t

                x = lift(a)
                w = plus(h, sub(x, scale(sig, rev(x))))
                c = lift([round(v) for v in a])
                v = plus(h, sub(c, scale(sig, rev(c))))
                assert T(v) == T(w) == T(h) and rev(rev(w)) == w
                u = lift([round(z) - z for z in a])
                assert sub(v, w) == sub(u, scale(sig, rev(u)))
                assert base(nearest(v, 1)) == v
    print("90 AP controls and 186 folded rounding checks")


def independent(n, l, h, tracks, coeff, C, c, w):
    """Separate aggregation in each residue with direct progression summation, no scale identities."""
    y = [[0, 0, 0] for i in range(6)]

    def acc(i, b, z):
        for k in range(3):
            y[i % 6][k] += b * z[k]

    def run(i, a, t, b):
        if not t:
            return
        z1 = t * (t - 1) // 2
        acc(
            i,
            b,
            (
                t,
                t * i + a * z1,
                t * i * i + 2 * i * a * z1 + a * a * t * (t - 1) * (2 * t - 1) // 6,
            ),
        )

    def fill(a0, b):
        for x in range(a0, min(b, a0 + 768)):
            run(x, 768, 1 + (b - 1 - x) // 768, alternating(x))

    fill(0, l)
    fill(h, n)
    # Work in natural residues, solve for unwrapped boundaries by direct modular lookup.
    for u in range(6):
        s, t = u % 2, u % 3
        v = 3 * s + 2 * ((2 * t) % 3)
        eps = dp.sign(c + w[0][s] + w[1][t])
        f = l + (u - l) % 6
        end = h + (u - h) % 6
        g = v + ((l + 5) // 6) * 6
        z = v + ((h - 13) // 6 + 1) * 6
        assert f <= g < z <= end
        run(f, 6, (g - f) // 6, 1)
        run(g, 6, (z - g) // 6, eps)
        run(z, 6, (end - z) // 6, 1)
    for (j, b), d in zip(tracks, coeff):
        # Remove the old square wave and directly count the literal signed bits in the first and last runs.
        for a in (1, 2, 3, 6, 7, 8, 9):
            first = j + a * b
            for x in range(768 // math.gcd(768, a)):
                z = first + a * x
                run(
                    z,
                    math.lcm(768, a),
                    (2 * C - 1 - x) // (768 // math.gcd(768, a)) + 1,
                    -alternating(z),
                )
            for t, m, eps in ((0, C + d, -L[a]), (C + d, C - d, L[a])):
                for x in range(6):
                    if x >= m:
                        break
                    run(first + a * (t + x), a * 6, (m - 1 - x) // 6 + 1, eps)
    return y


def example(e, make_record=False):
    V = 11**e
    n = 24 * V
    C = 3 * (1 << 19)
    W = V // 80
    tracks = slots(e, C, W)
    l = 12 * V + 111
    h = 13 * V - 222
    w = [[1, -1], [2, 0, -2]]
    c = 0
    S = plus(square_ap(0, 1, l), square_ap(h, 1, n - h))
    S = plus(S, moment_rows(dp.rect((2, 3), c, w, 6, l, h)))
    reserved = []
    for ix, (j, b) in enumerate(tracks):
        for a in range(1, 10):
            if L[a]:
                x = j + a * b
                assert x + (2 * C - 1) * a < l
                S = sub(S, square_ap(x, a, 2 * C))
                reserved.append((x, x + (2 * C - 1) * a, ix, a))
    reserved.sort()
    assert all(r < s for (_, r, _, _), (s, _, _, _) in zip(reserved, reserved[1:]))
    J = (h - 13) // 6 + 1 - (l + 5) // 6
    target = tuple(dp.sign(w[0][i % 2] + w[1][i % 3]) * (J // 24 * 24) for i in range(6))
    assert sum(target) == 0
    # Require exact target CRT totals, exact first two zeros at one and a nonzero second power sum.
    change = sub(target, S[:6])
    assert all(z % 2 == 0 for z in change)
    bare = base(change)
    t = plus(S, bare)
    assert linear(t) % 12 == 0
    t = plus(t, scale(-linear(t) // 6, sub(site(6), site(0))))
    assert t[:6] == target and linear(t) == 0
    t = t[:8] + (1 + (t[8] - 1) % 144,)
    v = sub(t, S)
    assert all(x % 2 == 0 for x in v)
    v = tuple(x // 2 for x in v)
    assert base(nearest(v, 1)) == v
    coeff = reduce_scales(v, 11, e)
    assert max(map(abs, coeff)) <= C and len(coeff) == len(tracks)

    def query(i):
        assert 0 <= i < n
        j = bisect_left(reserved, (i + 1,)) - 1
        if j >= 0:
            left, right, u, a = reserved[j]
            if i <= right and (i - left) % a == 0:
                return -L[a] if (i - left) // a < C + coeff[u] else L[a]
        if i < l or i >= h:
            return alternating(i)
        b = i - 3 * (i % 2) - 2 * ((2 * i) % 3)
        return 1 if b < l or b + 12 >= h else dp.sign(w[0][i % 2] + w[1][i % 3])

    rng = random.Random(1923)
    sample = [0, 1, n - 2, n - 1, l, h - 1, *[rng.randrange(n) for _ in range(128)]]
    for u, (j, b) in enumerate(tracks):
        for t0 in (0, C - 1 + coeff[u], C + coeff[u], 2 * C - 1, rng.randrange(2 * C)):
            if not 0 <= t0 < 2 * C:
                continue
            local = zero
            for a, x in enumerate(L):
                if not x or not a:
                    continue
                i = j + a * (b + t0)
                local = plus(local, scale(query(i), site(i)))
                sample.append(i)
            assert local == scale(1 if t0 < C + coeff[u] else -1, site(j))
    # Prescribe neither reflection using a verified unequal mirrored pair and an equal one.
    pairs = [query(i) * query(n - 1 - i) for i in sample]
    assert set(pairs) == {-1, 1}
    if make_record:
        substitutions = []
        for x, right, ix, a in reserved:
            split = C + coeff[ix]
            if split:
                substitutions.append([x, a, split, -L[a]])
            if split < 2 * C:
                substitutions.append([x + a * split, a, 2 * C - split, L[a]])
        wave = list(map(alternating, range(256)))
        return dict(
            n=n,
            grade=0,
            pins=[],
            pairs=[sample[pairs.index(i)] for i in [1, -1]],
            cells=[
                [0, l, "P", wave, substitutions],
                [l, h, "U", [2, 3], [[(l + 5) // 6, (h - 13) // 6 + 1, c, 1, w]]],
                [h, n, "P", wave, []],
            ],
        )
    dig = hashlib.sha256(bytes(query(i) + 1 for i in sample)).hexdigest()
    y = independent(n, l, h, tracks, coeff, C, c, w)
    assert moment_rows({i: tuple(row) for i, row in enumerate(y)}) == t
    assert sum(z[0] for z in y) == sum(z[1] for z in y) == 0
    assert sum(z[2] for z in y) == t[8] != 0
    print(
        "length",
        n,
        "mass per class",
        target[0],
        "orders 0,1,2",
        0,
        0,
        t[8],
        "tracks",
        len(tracks),
        "variable sites",
        len(reserved) * 2 * C,
    )
    # The reflected concatenation is of order exactly two too, now with twice this second moment.
    print(
        "max anchor count",
        max(map(abs, coeff)),
        "capacity",
        C,
        "raw integer coefficient bits",
        max(abs(x).bit_length() for x in nearest(v, 1)),
        "sample",
        len(sample),
        "digest",
        dig,
    )


if __name__ == "__main__":
    if len(sys.argv) == 3:
        import json

        out = example(int(sys.argv[1]), True)
        with Path(sys.argv[2]).open("x", encoding="utf-8") as file:
            json.dump(out, file, separators=(",", ":"))
        sys.exit()
    controls()
    for e in (19, 29):
        example(e)
