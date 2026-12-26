"""Part C. Exact Legendre multipliers, positivity witnesses and a sign check.

Use u = (1 + x)/2. All polynomial lists are in ascending powers of u.
"""
from functools import lru_cache
from math import comb, factorial


def mul(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, v in enumerate(a):
        if v:
            for j, t in enumerate(b):
                out[i + j] += v * t
    return out


def accumulate(dest, src, weight):
    for i, v in enumerate(src):
        dest[i] += weight * v


def chebyshev_sum(m):
    # Squared modulus of the geometric sum, before taking its sixth power.
    total = [m + 1] + [0] * m
    old, cur = [1], [-1, 2]
    for j in range(1, m + 1):
        accumulate(total, cur, 2 * (m + 1 - j))
        new = mul([-2, 4], cur)
        accumulate(new, old, -1)
        old, cur = cur, new
    return total


@lru_cache(maxsize=None)
def legendre(j):
    return [(-1) ** (j-i) * comb(j, i) * comb(j + i, j) for i in range(j+1)]


def moment(h, j, den):
    # Integrate u^i times the shifted Legendre polynomial by parts j times.
    # The answer is zero for i < j and (i!)^2 / ((i-j)! (i+j+1)!) otherwise.
    ratio = den * factorial(j) ** 2 // factorial(2 * j + 1)
    total = h[j] * ratio
    for i in range(j+1, len(h)):
        ratio, r = divmod(ratio * i * i, (i - j) * (i + j + 1))
        assert not r
        total += h[i] * ratio
    return total


@lru_cache(maxsize=None)
def data(m):
    p = chebyshev_sum(m)
    square = mul(p, p)
    h = mul(mul(square, square), square)
    n = 6 * m
    den = factorial(2 * n + 2)
    assert len(h) == n + 1
    moments = [moment(h, j, den) for j in range(n + 1)]
    assert moments[0] > 0
    return den, moments


def kernel(m, r, c):
    n = 6 * m
    den, moments = data(m)
    b = (n + 1) ** 2
    a = b - c * r
    assert a > 0 and n >= 4 * r
    d = 3 * r
    q = d ** 13
    out = [0] * (n + 1)
    for j in range(n + 1):
        if j <= r:
            e = q
        elif j >= 4 * r:
            e = 0
        else:
            x = j - r
            e = q - x ** 7 * sum(comb(6+i, i) * d ** (6-i) * (d-x) ** i
                                for i in range(7))
        assert 0 <= e <= q
        f = e * moments[0] + (q - e) * moments[j]
        accumulate(out, legendre(j), f * (2*j + 1) * a ** j * b ** (n-j))
    scale = q * moments[0] * b ** n
    for j in range(r + 1):
        # Direct integration of the product checks the prescribed moments.
        num = sum(v * (den // (i+1)) for i, v in enumerate(mul(out, legendre(j))))
        assert num * b ** j == den * scale * a ** j
    return out


def value(poly, i):
    # Positive scaling by 64^degree preserves the sign at u = i/64.
    n = len(poly) - 1
    return sum(v * i ** t * 64 ** (n - t) for t, v in enumerate(poly))


def positive(ctrl, depth):
    if min(ctrl) > 0:
        return 1
    assert depth and ctrl[0] > 0 and ctrl[-1] > 0
    left, right = [], []
    while ctrl:
        power = len(ctrl) - 1
        left.append(ctrl[0] << power)
        right.append(ctrl[-1] << power)
        ctrl = [a + b for a, b in zip(ctrl, ctrl[1:])]
    return positive(left, depth-1) + positive(right[::-1], depth-1)


def intervals(poly):
    n = len(poly) - 1
    # n! times the Bernstein coefficients. Split at midpoints when necessary.
    b = [sum(poly[j] * factorial(i) // factorial(i-j) * factorial(n-j)
             for j in range(i + 1)) for i in range(n + 1)]
    return positive(b, 12)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    print("J r negative_at_u_numerator_over_64_for_c1 positive_intervals_for_c320")
    for m in (9, 13, 16, 19):
        for r in (1, 2, 3, 5):
            test = kernel(m, r, 1)
            negative = next(i for i in range(64) if value(test, i) < 0)
            print(6 * m + 1, r, negative, intervals(kernel(m, r, 320)))
    assert value(kernel(54, 1, 320), 26) < 0
    print("J 325 r 1 C 320 negative at u = 26/64")
