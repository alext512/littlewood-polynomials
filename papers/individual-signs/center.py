"""A second calculation for the order-four, 3005-bit example, Python 3.11+.

Fit the least-norm vector to four vanishing moments, its fourth moment
and one alternating sum. Use closed forms for the starter and interpolate
the two parities of the series. No word-length loop and no use of the
construction's remainder, Gram, Taylor-reduction or series routines to
obtain the expected values.
"""
from functools import lru_cache
from fractions import Fraction as Q
from math import comb, factorial
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from lift import signs


def solve(matrix, target):
    rows = [[Q(v) for v in row+[a]] for row, a in zip(matrix, target, strict=True)]
    for i, row in enumerate(rows):
        assert row[i]
        rows[i] = [x/row[i] for x in row]
        for j in range(len(rows)):
            if j != i:
                factor = rows[j][i]
                rows[j] = [x-factor*y for x, y in zip(rows[j], rows[i], strict=True)]
    answer = [row[-1] for row in rows]
    assert [sum(a*b for a, b in zip(row, answer, strict=True)) for row in matrix] == target
    return answer


def powers(n, degree):
    # S_h(n) by summing (j+1)^(h+1) - j^(h+1).
    sums = []
    for h in range(degree+1):
        diff = n**(h+1) - sum(comb(h+1, i)*sums[i] for i in range(h))
        val, r = divmod(diff, h+1)
        assert not r
        sums.append(val)
    return sums


def newton(first, at):
    value = 0
    for degree in range(len(first)):
        value += first[0] * comb(at, degree)
        first = [y-x for x, y in zip(first, first[1:])]
    return value


def parity_sum(f, lo, hi, parity):
    lo += (parity-lo) % 2
    count = (hi+1-lo)//2
    if count <= 0:
        return 0
    # Sum a quartic over an arithmetic progression in [lo, hi).
    if count < 6:
        return sum(f(lo+2*i) for i in range(count))
    v = [0]
    for i in range(5):
        v.append(v[-1]+f(lo+2*i))
    return newton(v, count)


def inspect():
    n = 24 * 4096**250
    F = 3072 * 134471841**31
    low = 4096**30
    T = low + (n-low) % (2*F)
    L = (T-4)//2
    assert T == 2*L+4 and T >= low
    assert (n.bit_length(), F.bit_length(), T.bit_length()) == (3005, 849, 849)
    P = (1, -4, 6, -4, 1)
    H = (1, -5, 10, -10, 5, -1)
    R = (1, -4, 5, 0, -5, 4, -1)
    # P = (1-X)^4 and R = (1-X)^5(1+X). No forced extra factors.
    def C(j):
        if 0 <= j < 2*L:
            return comb(min(j, 2*L-1-j)+4, 4)
        return 0
    c = 2*comb(L+4, 5)
    small = 1+(c-1) % 4
    t = (small-c)//4
    M = 4**4 * factorial(4) * 2**5
    alternating = (64*t+2*M) % (4*M) - 2*M
    z, rem = divmod(alternating-64*t, 128)
    assert not rem
    def initial(j):
        return (sum(a*C(j-i) for i, a in enumerate(P))
                + (4*t*P[j] if 0 <= j < len(P) else 0)
                + (4*z*H[j] if 0 <= j < len(H) else 0))
    moments = powers(T, 8)
    alt = [2**(i+1)*v-moments[i] for i, v in enumerate(powers(T//2, 4))]
    matrix = [moments[i:i+5]+[alt[i]] for i in range(5)] + [alt+[T]]
    fit = solve(matrix, [0, 0, 0, 0, 24*small, alternating])

    # The least-norm W is a quartic plus a multiple of (-1)^j.
    # The extension of W/R has denominator dividing R^2. The two
    # parity subsequences have degree at most nine in the half-index.
    first = []
    for j in range(24):
        w = sum(fit[i]*j**i for i in range(5)) + fit[5]*(-1)**j
        first.append(w-sum(R[i]*first[j-i] for i in range(1, min(j, 6)+1)))
    for i in range(20, 24):
        assert newton(first[i%2:20:2], i//2) == first[i]

    @lru_cache(maxsize=256)
    def rounded(j):
        if j < 0:
            return 0
        # A/R = (C+4t)/(1-X^2) + 4z/(1+X).
        b = j % 2
        a = (parity_sum(C, 0, min(L, j+1), b)
             + parity_sum(C, L, min(2*L, j+1), b)
             + 4*t*(1-b) + 4*z*(-1)**b)
        projected = newton(first[b:20:2], j//2)
        q = (projected-a)/4
        return (2*q.numerator+q.denominator)//(2*q.denominator)

    def directed(j):
        return initial(j) + 4*sum(r*rounded(j-i) for i, r in enumerate(R))

    # Obtain the actual outputs only after setting up the independent calculation.
    rule = signs(n, 4)
    center = rule.odd
    assert rule.T == T and rule.seed.F == F and not any(center.beta.values())
    sites = set(range(11)) | {T//3, T//7, T//9, T//13, 2**127 + 9, 2**500 - 1}
    sites.update(range(L-9, L+13))
    sites |= {T-1-i for i in sites}
    qs = set()
    for j in sorted(sites):
        assert initial(j) == center.initial(j)
        assert tuple(rounded(j-i) for i in range(6, -1, -1)) == center.quotient(j-6, 7)
        qs.update(range(max(0, j-6), j+1))
        assert directed(j) == center.directed(j)
        val, odd = divmod(directed(j)+directed(T-1-j), 2)
        assert not odd and val % 2 and abs(val) <= 8193 and center(j) == val
    assert all(rounded(j) == 0 for j in range(T-6, T))
    assert (center(T//2), center(T//2+1)) == (3, -3)
    print("Length bits, seed bits, center bits", n.bit_length(), F.bit_length(), T.bit_length())
    print("Fourth moment, alternating sum before rounding", 24*small, alternating)
    print("Independent central sites, rounded quotient entries", len(sites), len(qs))
    print("Right half of center starts", center(T//2), center(T//2+1))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    inspect()
