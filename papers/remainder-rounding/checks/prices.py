"""Exact evaluations of Part A (3), (4), (6), (8) and (13)."""

from fractions import Fraction
from functools import lru_cache
from math import prod


@lru_cache(None)
def bases(n):
    ans = []
    p = 2
    while p * p <= n:
        if n % p == 0:
            ans.append(p)
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        ans.append(n)
    return tuple(ans)


@lru_cache(None)
def phi(n):
    for p in bases(n):
        n = n // p * (p - 1)
    return n


def adjacent(s, t):
    a, b = sorted((s, t))
    if b % a:
        return 0
    f = bases(b // a)
    return f[0] if len(f) == 1 else 0


def forced(k, n, s):
    (p,) = bases(s)
    a = phi(s)
    # Strict inequality. The ratios increase through k.
    power = p**k
    numerator = factorial = 1
    for j in range(1, k + 1):
        numerator *= n
        factorial *= j
        if numerator**a >= power * factorial**a:
            return j - 1
    return k


def list_b(k, n):
    assert n >= (2*k)**4
    m = {1: k + 1}
    powers = []
    for s in range(2, 2*k + 1):
        f = bases(s)
        a = phi(s)
        if len(f) != 1 or f[0]**k < (2*k)**a:
            continue
        b = forced(k, n, s)
        m[s] = b + 2 if b else 1
        powers.append((s, f[0], a, b))
    for x, p, a, b in powers:
        for y, q, c, d in powers:
            # Since p,q <= 2k, the sum of exponents must be at least ac.
            if p >= q or a*b + c*d < a*c:
                continue
            if q**(a*b) * p**(c*d) >= (2*k)**(a*c):
                m[x*y] = 1
    for s in m:
        for t in range(1, s + 1):
            if s % t == 0:
                assert m[t] >= m[s]
    return m


def price(s, m, n):
    b = m.get(s, 0)
    a = s**(b + 1) * (6 * max(1, b))**b
    u = phi(s)
    for t, c in m.items():
        p = adjacent(s, t)
        if p:
            a *= p**((c * min(u, phi(t)) + u - 1) // u)
    return Fraction(a, n**b)


def ceiling_log(x):
    return (x - 1).bit_length()


def guards():
    n = 2**1024
    print("n = 2^1024")
    print("k, degree, D, A, last maximizer, ceil(log2 delta)")
    for k in (1, 2, 4, 8, 16):
        m = list_b(k, n)
        r = sum(b * phi(s) for s, b in m.items())

        def C(j):
            return r * 2**r * (j + r)**r

        D = 2
        while D < max(r, max(m)) or 2**D <= (1 + 2*(D+1)*C(D))**r:
            D *= 2
        assert n >= 18 * D**7
        E = 100 * r * ceiling_log(1000 * n * r * C(n))
        A, t = max((price(s, m, n), s) for s in range(1, D + 1))
        A = max(Fraction(1), A)
        loss = 2**32 * D**13 * A**2 * E**3
        assert 1 <= loss <= n // 2
        g = prod(bases(s)[0]**b for s, b in m.items() if len(bases(s)) == 1)
        R, Z = (n+3)//4, n//(4*k)
        assert 4 * sum(b * (s-1) for s, b in m.items()) <= n
        # The second guard is a LOWER bound on Delta. Test it directly
        # and also with the smaller value 1/n, independent of price bounds.
        assert 4 * g * 2**k * n <= R * Z**k * loss
        assert 4 * g * 2**k * n <= R * Z**k
        assert loss.denominator == 1
        print(k, r, D, A, t, ceiling_log(2*loss.numerator) - 1024)


def mixed():
    assert [forced(24, 2**24 + u, 2) for u in (-2, 0, 2)] == [1, 0, 0]
    for k, h in ((256, 40), (1024, 65), (2048, 80), (4096, 96)):
        n = 2**h
        m = list_b(k, n)
        pure = {s: b for s, b in m.items() if len(bases(s)) <= 1}
        a = price(6, pure, n)
        assert a.denominator == 1 and 6 in m
        print("k", k, "log2 n", h, "mixed", sorted(set(m)-set(pure)))
        print("floor(log2 price at 6 without mixed rows)", a.numerator.bit_length()-1)


def excess():
    checked = 0
    for D in range(2, 41):
        for s in range(1, D + 1):
            u = phi(s)
            for v in range(1, D + 1):
                # Maximize all other allowed excesses at once.
                left = 1
                for t in range(1, D + 1):
                    p = adjacent(s, t)
                    if p:
                        e = min(D, u * v // phi(t))
                        left *= p**(e * min(u, phi(t)))
                assert left <= D**(5*v*u)
                checked += 1
        for h in range(D):
            for m in range(h + 1):
                assert (6*h)**h <= (6*m)**m * (18*D)**(h-m)
    print("excess envelopes", checked)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    guards()
    mixed()
    excess()
