"""Exact integer checks for Theorem 1 of the companion. Python 3.11+.

With --cross-check, also compute the norms by a separate direct multiplication.
No file I/O, network, randomness or work proportional to the stated length.
"""
import argparse
from itertools import combinations
from math import comb, gcd, lcm
import sys

if not __debug__:
    sys.exit("Run with assertions enabled")

p, s, k = 29, 58, 1628
B = lcm(*range(1, 162))
L, N = B//p, p**(s+1)
A = 4096*L
n = int("2867960298794081331565883969874207101206022"
        "05436581193369040039197931714059928993792000")
R = [(k*(166-i)+6900)//13695 for i in range(1, 166)]
V = list(range(28, 0, -1))
norm_R = 48177775801782125908080184
norm_V = 8448006867730136622612


def degree(weights):
    return sum(i*c for i, c in enumerate(weights, 1))


def log_derivative(weights):
    """First half and reciprocity. b_i[r] stores a sum of previous coefficients."""
    q = degree(weights)
    rows = [(i, i*c, [0]*i) for i, c in enumerate(weights, 1) if c]
    last = norm = 1
    for j in range(1, q//2+1):
        a = 0
        for i, w, bucket in rows:
            bucket[(j-1) % i] += last
            a -= w*bucket[j % i]
        last, rem = divmod(a, j)
        assert not rem
        norm += abs(last)
    if q % 2 == 0 and sum(weights) % 2:
        assert not last
    return 2*norm - (abs(last) if q % 2 == 0 else 0)


def direct(weights):
    """Multiply by 1-X^i once per factor. Store the leading half.

    For a polynomial P of degree q, the other half obeys
    P[q-j]=sign*P[j]. Extend only the coefficients needed by the next step.
    """
    half, q, sign = [1], 0, 1
    for i, w in enumerate(weights, 1):
        for _ in range(w):
            h = (q+i)//2
            old = half + [sign*half[q-j] if j <= q else 0
                          for j in range(len(half), h+1)]
            half = old[:i] + [a-b for a, b in zip(old[i:], old)]
            q, sign = q+i, -sign
    assert q == degree(weights)
    return 2*sum(map(abs, half)) - (abs(half[-1]) if q % 2 == 0 else 0)


def arithmetic():
    assert k == (p-1)*s+4
    assert B == L*p and gcd(L, p) == 1 and B < 2**227
    assert all(B % j == 0 for j in range(1, 162)) and not any(R[161:])
    assert n % A == 0 and n % p == 18 and 2*(n-p*A) < 3*N <= 2*n
    assert 3*n < 5*N and 3*(n-k*(B-1)) >= 4*N and k*L+p <= n
    assert 2**287 < n < 2**288 and 4096-1 >= k
    assert 0 < 2*(p**s) < n and n//p > p**s and n//p+1 < 2*p**s
    assert (n//p) % 2 == 0
    M = 2**26
    assert 26*k*(k+1)//2+k+27*p < M+1
    G = 4*(k+p)*k*288
    assert G < 2**32 and G*512 < 2**87
    assert 4*M**3*G*2**174 < n
    assert sum(R) == k and R[p-1] and degree(R) == 90645
    assert norm_R < 2**86
    assert sum(V) == 406 and degree(V) == 4060
    assert 4*sum(V)+4 == k and norm_V < 2**73
    assert 2*16*norm_V**4 < 2**(210+87)
    assert k-87 == 1541
    assert n//(3*k*B) > 2**48 and B+n//3 < n//2
    assert max(p*k, p+(4*degree(V)+4)*L) < n//2
    assert 47*33 > 1541 and 47*5 > 210
    assert 33+28*56+27 == k and 33 >= 5 and 56-4 == 52
    assert 2**215 < p**52 and n//2+5*p+k*B < n
    assert n//(12*p) > 2**270 and p+5*p*(n//(12*p)) < n//2
    assert all(gcd(i, p) == 1 for i in range(1, 29))
    print("B", B)
    print("n", n)


def profiles():
    choices = list(combinations(range(18), 9))
    sizes = [len(choices)]
    for j in range(1, 5):
        choices = [c for c in choices if
                   (2*sum(comb(i, j) for i in c)-comb(18, j+1)) % p == 0]
        if j == 3:
            print("Positive sets at order", k)
            for c in choices:
                print(*c)
                assert any((i in c) != (17-i in c) for i in range(9))
        sizes.append(len(choices))
    assert sizes == [48620, 1564, 44, 4, 0]
    print("Counts", *sizes)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cross-check", action="store_true")
    args = parser.parse_args()
    arithmetic()
    profiles()
    for name, e, expected in (("V", V, norm_V), ("R", R, norm_R)):
        assert log_derivative(e) == expected
        if args.cross_check:
            assert direct(e) == expected
        print(name, "order", sum(e), "degree", degree(e), "norm", expected)
    print("Passed with direct multiplication." if args.cross_check else "Passed.")
