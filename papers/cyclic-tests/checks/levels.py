"""Part A. Exact Taylor divisions and simultaneous correction at odd orders."""
from math import comb


def valuation(x):
    return (x & -x).bit_length() - 1 if x else float('inf')


def add(a, b, weight=1):
    c = a + [0] * max(0, len(b) - len(a))
    for j, v in enumerate(b):
        c[j] += weight * v
    return c


def mul(a, b, width=None):
    if width is None:
        width = len(a) + len(b) - 1
    out = [0] * width
    for i, v in enumerate(a[:width]):
        if v:
            for j, t in enumerate(b[:width - i]):
                out[i + j] += v * t
    return out


def series(n, width):
    """U_n(1 + Y), in ascending degree."""
    return [comb(n, j + 1) for j in range(width)]


def dyadic_product(x, T):
    u = 2 ** x + 2
    z = [1]
    S = 0
    for i in range(u.bit_length()):
        g = 1 << i
        factor = [2] + series(g, g)
        for _ in range(u // g):
            S += 1
            z = mul(z, factor)
    degree = len(z) - 1
    k = T - degree
    bound = k + u - 3
    assert S == 2 * u - 2 and z[0] == 1 << S
    assert degree == (x + 1) * (1 << x) + 4
    assert z[-1] == 1 and not any(v % 2 for v in z[:-1])
    assert bound == k - u - 1 + S
    return z, S, k, u, bound


def scaled(numer, z):
    """Coefficient i of numer/z multiplied by z[0] ** (i+1)."""
    coeff = []
    factors = [0] + [v * z[0] ** i for i, v in enumerate(z[1:])]
    for i, x in enumerate(numer):
        coeff.append(x * z[0] ** i - sum(coeff[i-j] * factors[j]
                                        for j in range(1, min(i + 1, len(z)))))
    return coeff


def truncate(coeff, S, stop):
    b = S * (stop + 1) - valuation(coeff[stop])
    assert b >= 0
    out = []
    for i in range(stop + 1):
        a, rem = divmod(coeff[i] << b, 1 << ((i + 1) * S))
        assert not rem and a % 2 == (i == stop)
        out.append(a)
    return out


def divide(numer, denom, width):
    q = []
    for i in range(width):
        t = numer[i] - sum(denom[i - j] * q[j] for j in range(i))
        a, rem = divmod(t, denom[0])
        assert rem == 0
        q.append(a)
    assert mul(q, denom, width) == numer
    return q


def levels(x, T):
    z, S, k, u, A = dyadic_product(x, T)
    m = k - u
    tests = truncations = negative = 0
    delays = []
    for a in range(A + 3):
        first = None
        for c in (1, 3, 35, 405):
            numer = series(c << a, m)
            coeff = scaled(numer, z)
            val = [valuation(v) - (i + 1) * S for i, v in enumerate(coeff)]
            if a:
                for i, v in enumerate(val):
                    assert v >= a - S - i
                    assert (v == a - S - i) == (i & (1 << x) == 0)
                    tests += 1
            stop = next((i for i, v in enumerate(val) if v <= 0), None)
            if a > A:
                assert stop is None
                continue
            assert max(0, a - S) <= stop <= min(m - 1, max(0, a - S + 2 ** x))
            if a <= S:
                assert stop == 0
            if a == A:
                assert stop == m - 1 and val[stop] == 0
            if first is None:
                first = stop, val[stop]
                if stop > max(0, a - S):
                    delays.append(stop - (a - S))
            assert first == (stop, val[stop])
            if (k, a) == (92, 79):
                assert a - S == 61 and stop == 64
            v = truncate(coeff, S, stop)
            q = divide(mul(z, v, stop + 1), numer, stop + 1)
            assert q == [1 << -val[stop]] + [0] * stop
            negative += val[stop] < 0
            truncations += 1
    print("k", k, "u", u, "A", A, "equality tests", tests,
          "truncations", truncations, "negative valuations", negative,
          "delayed starts", len(delays), "max delay", max(delays, default=0))


def remainder(a, poly):
    b = a[:]
    n = len(poly) - 1
    assert poly[-1] == 1
    for i in range(len(b) - 1, n - 1, -1):
        t = b[i]
        for j, v in enumerate(poly):
            b[i - n + j] -= t * v
    return (b + [0] * n)[:n]


def powers(a, poly):
    prod, x = [1], [1, 1]
    for _ in range(a):
        prod = remainder(mul(prod, add([1], x)), poly)
        x = remainder(mul(x, x), poly)
    return prod


def solve(rows):
    """Fraction-free elimination, with a unimodular determinant check."""
    n = len(rows)
    previous = 1
    for j in range(n):
        pos = next(i for i in range(j, n) if rows[i][j])
        rows[j], rows[pos] = rows[pos], rows[j]
        pivot = rows[j][j]
        for i in range(j + 1, n):
            for t in range(n, j - 1, -1):
                q, r = divmod(pivot * rows[i][t] - rows[i][j] * rows[j][t], previous)
                assert r == 0
                rows[i][t] = q
        previous = pivot
    assert abs(previous) == 1
    sol = [0] * n
    for i in reversed(range(n)):
        v = rows[i][n] - sum(rows[i][j] * sol[j] for j in range(i + 1, n))
        sol[i], r = divmod(v, rows[i][i])
        assert r == 0
    return sol


def combine():
    parts = [mul(series(3, 3), series(9, 9)), mul(series(5, 5), series(5, 5)),
             series(7, 7)]
    poly = mul(mul(*parts[:2]), parts[2])
    d = len(poly) - 1
    z, S, k, u, A = dyadic_product(3, 64)
    assert A == 35
    cases = local = 0
    for a in range(32, 36):
        numer = series(1 << a, k - u)
        coeff = scaled(numer, z)
        stop = next(i for i, t in enumerate(coeff) if valuation(t) <= (i + 1) * S)
        w = stop + 1
        for c in (1, 9, 25, 77, 1575):
            for length in (2, 3, 7):
                assert stop >= length
                v = truncate(coeff, S, stop)
                offsets = [-3 if i % 2 == 0 else 7 for i in range(length)]
                v = add(v, mul(numer, offsets, w), 2)
                rows, targets = [], []
                for p in parts:
                    h = v[:]
                    for i in range(length):
                        val = h[i] % p[0]
                        if val % 2:
                            val -= p[0]
                        h = add(h, [0] * i + p, (val - h[i]) // p[0])
                        assert not h[i] % 2 and abs(h[i]) <= p[0]
                    targets.append(h[:length])
                    rhs = remainder([-x for x in h[length:]], p)
                    g = powers(a, p)
                    cols = [remainder([0] * j + g, p) for j in range(d)]
                    rows.extend([list(col) + [t] for col, t in zip(zip(*cols), rhs)])
                    local += 1
                sol = solve(rows)
                change = [0] * length + mul(powers(a, poly), sol)
                for p, target in zip(parts, targets):
                    assert not any(remainder(add(add(v, change), target, -1), p))
                final = add(v, [0] * length + mul(numer, sol, w))[:w]
                assert final[:length] == v[:length]
                assert [v % 2 for v in final] == [0] * stop + [1]
                divide(mul(mul(z, series(c, w), w), final, w), series(c << a, w), w)
                cases += 1
    print("coupled systems", cases, "projected targets", local,
          "square matrix order", d, "includes multiplicities at 3 and 5")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    for params in ((3, 64), (3, 128), (5, 256)):
        levels(*params)
    combine()
