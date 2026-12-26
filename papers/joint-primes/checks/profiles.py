"""Finite score and majority calculations for the first progression."""

from itertools import product
from math import comb, prod


def sign(t):
    return int(t > 0) - int(t < 0)


def scores():
    # A sorted value represents four units. Each tail takes p units.
    for p in (3, 5, 7, 11):
        count = unbalanced = 0
        odd = range(-5, 6, 2)
        for first in product(odd, repeat=2):
            for middle in product((-2, 0, 2), repeat=p - 3):
                x = first + middle
                last = -sum(x)
                if abs(last) > 6:
                    continue
                assert last % 2 == 0
                row = sorted(x + (last,))
                support = sum(v != 0 for v in row)
                score = sum(row[p-1-j//4] - row[j//4] for j in range(p))
                assert score >= 4 * (min(p, 2*support) - 4)
                count += 1
                unbalanced += int(4 * sum(v > 0 for v in row) > 3*p)
        print("scores", p, count, "large positive share", unbalanced)


def cuts():
    for s in range(1, 13):
        b = comb(2*s, s)
        total = sum(abs(2*i-2*s) * comb(2*s, i) for i in range(2*s+1))
        assert total == 2*s*b
        # The conditional mean of majority given ++ is 2c_s.
        z = sum(sign(2*i+4-2*s) * comb(2*s-2, i) for i in range(2*s-1))
        assert 2*z == b and comb(2*s+2, s+1) < 4*b
    print("central binomial cuts and conditional means through 12")


def character(p):
    chi = [0] + [-1] * (p-1)
    for x in range(1, p):
        chi[x*x % p] = 1
    return chi


def row(p):
    chi = character(p)
    b = [v + chi[x-1] for x, v in enumerate(chi)]
    assert sum(b) == 0 and all(v % 2 == int(x < 2) for x, v in enumerate(b))
    assert sum(v * chi[x-1] for x, v in enumerate(chi)) == -1
    for t in range((p-1)//2):
        assert sum(v * comb(x, t) for x, v in enumerate(b)) % p == 0
    return b


def doubled(p):
    # At most one of the two characters vanishes. Split its mass equally.
    chi = character(p)
    return [(x, (chi[x] or y) + (chi[x-1] or y))
            for x in range(p) for y in (-1, 1)]


def majority(primes):
    s = len(primes)
    size = prod(2*p for p in primes)
    marginals = [[0] * p for p in primes]
    total = 0
    for point in product(*(doubled(p) for p in primes)):
        majority_value = sign(sum(z for x, z in point))
        total += majority_value
        for sums, (x, z) in zip(marginals, point):
            sums[x] += majority_value
    assert total == 0
    maxima = []
    for p, sums in zip(primes, marginals):
        error = [4**s * p * value - comb(2*s, s) * b * size
                 for value, b in zip(sums, row(p))]
        assert sum(error) == 0
        maxima.append(max(map(abs, error)))
    print("majority", ",".join(map(str, primes)), "max correction numerators",
          ",".join(map(str, maxima)), "denominator", size * 4**s)


if __name__ == "__main__":
    assert __debug__
    scores()
    cuts()
    for prime in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47):
        row(prime)
    majority((5, 7))
    majority((7, 11, 13))
