"""Small independent exact GF(2) checks of common divisors, periods and band endpoints.
W=exp(w) is reduced on purpose. No assertion about a small analytic onset.
"""

from functools import lru_cache
import math, random


def primes(L):
    return [p for p in range(2, L + 1) if all(p % d for d in range(2, math.isqrt(p) + 1))]


def pmul(u, v):
    y = 0
    while v:
        t = v & -v
        y ^= u << (t.bit_length() - 1)
        v -= t
    return y


def split(u, v):
    q = 0
    while u.bit_length() >= v.bit_length():
        t = u.bit_length() - v.bit_length()
        q ^= 1 << t
        u ^= v << t
    return q, u


def residue(n, B):
    # Binary powering on the pair Z^n, U_n.
    a = 1
    v = 0
    for bit in bin(n)[2:]:
        v = split(pmul(1 ^ a, v), B)[1]
        a = split(pmul(a, a), B)[1]
        if bit == "1":
            v ^= a
            a = split(a << 1, B)[1]
    if n <= 2000:
        assert v == split((1 << n) - 1, B)[1]
    return v


def check(k, X, W):
    assert 2 * X > k and X >= 4 * W and k <= 64
    # s>=1024 would have p^k<=s^64<4^(s/2) by monotonicity.
    A = {}
    M = 1
    J = k + 1
    L = k + 1
    P = 1 << 0
    V = 1
    for _ in range(k):
        P = pmul(P, 3)
    for p in primes(1024):
        s = p
        top = 0
        last = 0
        while W ** (s - s // p) * p**k >= X ** (s - s // p):
            f = s - s // p
            b = 0
            while b < k and (2 * X) ** ((b + 1) * f) < p**k * math.factorial(b + 1) ** f:
                b += 1
            assert b < k
            assert (b > 0) == (p**k > (2 * X) ** f)
            assert X ** ((b + 1) * f) * 2 ** ((b + 1) * f) >= math.factorial(b + 1) ** f * p**k
            assert math.factorial(b) ** f * p**k > (2 * X) ** (b * f)
            poly = sum(1 << (j * (s // p)) for j in range(p))
            for _ in range(b):
                P = pmul(P, poly)
            V = pmul(V, poly)
            if p == 2:
                J += b * f
                L += (b + 1) * f
            if b:
                last = s
            top = s
            s *= p
        if p > 2 and top:
            if top != last:
                A[p] = top
            if last:
                M *= last
    B = pmul(P, V)
    T = 1 << (J - 1).bit_length()
    D = 1 << (L - 1).bit_length()
    M *= T
    Z = D * math.prod(A.values())
    step = math.lcm(M, Z)
    Delta = step // M
    assert residue(M, P) == residue(step, B) == 0
    assert all(residue(M // p, P) != 0 for p in primes(1024) if M % p == 0)
    assert all(residue(step // p, B) != 0 for p in primes(1024) if step % p == 0)
    rng = random.Random((k << 22) + X)
    seen = set()
    for i in range(1, 1 + min(128, Delta)):
        n = M * i
        w = residue(n, B)
        a, e = split(w, P)
        assert not e and a not in seen
        seen.add(a)
        assert w == residue(n + step, B)
    for i in range(128):
        n = rng.randrange(1, 100) * M if i % 2 else rng.randrange(1, X * 5)
        assert (residue(n, P) == 0) == (n % M == 0)
    # Test the count with sampled integer thresholds and a compressed index space.
    for scale in (20, 24, 101, 510):
        W0 = max(1, X // max(1, M))
        E = min(Delta, 100)
        t = [rng.randrange(4 * W0 + 1) for _ in range(E)]
        bad = []
        for m in range(W0, 2 * W0):
            r = m % E
            if m * (10 * scale + 1) >= t[r] * (10 * scale) and m * scale < t[r] * (scale + 2):
                bad.append(m)
                assert 3 * W0 * scale >= (scale + 2) * t[r]
        assert len(bad) * scale <= 6 * W0 + E * scale
    print(
        k,
        X,
        W,
        "M",
        M,
        "excess 2 factor",
        D // T,
        "window prime powers",
        list(A.values()),
        "Delta",
        Delta,
        "deg B",
        B.bit_length() - 1,
    )


if __name__ == "__main__":
    for k, j in [(12, 7), (16, 7), (16, 10), (24, 10), (31, 15), (42, 10), (53, 15), (64, 20)]:
        check(k, 1 << j, 8)
