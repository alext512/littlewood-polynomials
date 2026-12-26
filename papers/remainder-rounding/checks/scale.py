"""Part E. Starting products, second extension prices and Vandermonde signs."""

from itertools import permutations
from math import comb, factorial, isqrt
from pathlib import Path
from runpy import run_path

arithmetic = run_path(str(Path(__file__).with_name("prices.py")))
bases, phi, price = (arithmetic[k] for k in ("bases", "phi", "price"))


def budget(u):
    return sum((1 << j)*(u >> j) for j in range(u.bit_length()))


def remainder(a, b):
    while a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length()-b.bit_length())
    return a


def times(a, b):
    result = 0
    while b:
        if b & 1:
            result ^= a
        b >>= 1
        a <<= 1
    return result


def binary():
    powers = []
    for s in range(2, 181):
        if len(bases(s)) == 1:
            (p,) = bases(s)
            powers.append((p, s, phi(s), sum(1 << (j*s//p) for j in range(p))))
    cases = dyadic = odd = exact = 0
    for n in range(2, 993, 2):
        T = n & -n
        for k in range(1, min(T, 91)):
            e = T-k-1
            r = 1
            while budget(r) <= e:
                r += 1
            assert budget(r-1) <= e
            # Z is the h-th root of z. All comparisons use integer powers.
            z, h = 2**(1+isqrt(4*k-1)), 1
            if 2**k > z**r:
                z, h = 2**k, r
            rows = [row for row in powers if row[1] <= 2*k]
            for p, s, a, _ in rows:
                if p != 2 and n % s and p**(k*h) > z**a:
                    z, h = p**k, a
            P = 1
            for _ in range(k):
                P = times(P, 3)
            for p, s, a, f in rows:
                b, x, y = 0, p**(k*h), z**a
                while y**(b+1) < x:
                    P = times(P, f)
                    b += 1
                exact += int(y**(b+1) == x)
                if p == 2:
                    assert b <= (r-1)//(s//2)
                    dyadic += int(b > 0)
                else:
                    assert b == 0 or n % s == 0
                    odd += int(b > 0)
            assert P.bit_length() <= n and remainder((1 << n)-1, P) == 0
            cases += 1
    print("binary divisions", cases, "positive dyadic", dyadic,
          "positive odd", odd, "exact ratio boundaries", exact)


def second():
    samples = missing = 0
    for K in (3, 7, 10, 16, 23, 41, 60):
        D = 2*K*K
        rows = {i: K//phi(i) for i in range(1, D+1) if phi(i) <= K}
        n = 6*D**12
        for s in range(1, D+1):
            a = price(s, rows, n)
            assert a <= (D**2 if s in rows else D**7)
            missing += int(s not in rows)
            samples += 1
    print("second price tests", samples, "absent orders", missing)


def vandermonde():
    for u in range(2, 8):
        h = comb(u, 2)
        sums = [0]*(h+1)
        support = set()
        for row in permutations(range(u)):
            exponent = sum(x*u**j for j, x in enumerate(row))
            assert exponent not in support
            support.add(exponent)
            inversions = sum(y > x for j, x in enumerate(row) for y in row[:j])
            term = (-1)**inversions
            for j in range(h+1):
                sums[j] += term
                term, r = divmod(term*(exponent-j), j+1)
                assert r == 0
        assert sums[h] and not any(sums[:h]) and len(support) == factorial(u)
        print("base", u, "support", len(support), "order", h)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    binary()
    second()
    vandermonde()
