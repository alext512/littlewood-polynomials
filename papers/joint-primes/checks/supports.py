"""Minimum supports, rational cuts and the two thresholds near 8/3."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import orders


def histogram(p, m, sign=1):
    row = ([(-1)**m, 1] + [2]*((m-1)//2) + [-2]*(m//2) + [0]*(p-1-m))
    assert len(row) == p and sum(row) == 0
    return tuple(sign*x for x in row)


def two_corners(p, q, m, n, w):
    # Include the single-entry axes also for small m, n in the finite tests.
    def price(i, j):
        if not i+j:
            return Fraction(0)
        return Fraction(2*(w[0]*i*q + w[1]*j*p), w[1]*(i*q + j*p - 2*i*j))

    return max(Fraction(w[0]*(2 if m >= 2 else 1), w[1]),
               Fraction(2 if n >= 2 else 1),
               price(m//2, (n-1)//2), price((m-1)//2, n//2))


def all_sizes(p, q, m, n, w):
    return min(orders.cuts(histogram(p, m), histogram(q, n, sign), w)
               for sign in (-1, 1))


def supports(p):
    feasible = {t: set() for t in range(1, p//2+2)}
    for rest in product((-2, 0, 2), repeat=p-2):
        a = -1-sum(rest)
        if abs(a) != 1:
            continue
        row = (a, 1) + rest
        m = sum(bool(x) for x in row) - 1
        assert sorted(row) == sorted(histogram(p, m))
        t = orders.first(row)
        assert t <= p//2+1
        for j in range(1, t+1):
            feasible[j].add(m)
    print("M", p, [min(s) for s in feasible.values()])
    return feasible


def small():
    ps = orders.primes(13)
    rows = {p: supports(p) for p in ps}
    count = optima = extra = 0
    for p, q in combinations(ps, 2):
        for w in [(1, 1), (3, 4), (1, 3), (p*p, q*q)]:
            prices = {(m, n): all_sizes(p, q, m, n, w)
                      for m in range(1, p) for n in range(1, q)}
            for t, u in product(rows[p], rows[q]):
                a, b = rows[p][t], rows[q][u]
                opt = min(prices[i, j] for i in a for j in b)
                assert opt == prices[min(a), min(b)]
                optima += 1
                count += len(a)*len(b)*2
                extra += opt > two_corners(p, q, min(a), min(b), w)
    print("complete orientation pairs", count, "optima", optima,
          "supplementary singleton cuts at small or unbalanced tests", extra)


def knots(p, q, m, n, w):
    # Evaluate all breakpoints, including singletons, in both orientations.
    def top(length, mass, negative):
        a, b = (mass-1)//2, mass//2
        if negative:
            a, b = b, a
        return {(0, 0), (a, 2*a), (mass-a, mass), (length-mass+b, mass),
                (length-b, 2*b), (length, 0)}

    prices = []
    for same in (False, True):
        num, den = 0, 1
        for i, x in top(p, m, False):
            for j, y in top(q, n, same):
                s = w[0]*x*q + w[1]*y*p
                d = i*q + j*p - 2*i*j
                if d and s*den > num*d:
                    num, den = s, d
        prices.append(Fraction(num, w[1]*den))
    return min(prices)


def comparisons():
    count = 0
    for p, q in [(11, 13), (17, 19), (37, 41), (43, 53)]:
        for i, j in product(range(1, p), range(1, q)):
            for w in ((1, 1), (9, 10), (1, 3)):
                assert knots(p, q, i, j, w) == all_sizes(p, q, i, j, w)
                count += 1
    print("all knots vs all sizes for all histograms", count)
    rows = flows = 0
    failures = []
    for p, q in [(43, 47), (47, 53), (71, 73), (79, 83), (101, 107)]:
        for w in [(39, 40), (1, 1), (999, 1000)]:
            for i, j in product(range(3, p//2+2), range(1, q//2+2)):
                if not ((50*i <= 13*p and 50*j <= 13*q) or
                        (5*i >= p and 5*j >= q)):
                    continue
                ans = two_corners(p, q, i, j, w)
                opt = knots(p, q, i, j, w)
                if ans != opt:
                    failures.append([p, q, i, j, w, ans, opt])
                rows += 1
                if (i+j) % 19 == 0:
                    x = histogram(p, i)
                    ys = [histogram(q, j, e) for e in (-1, 1)]
                    assert any(orders.flow(x, y, w, opt) for y in ys)
                    less = opt - Fraction(1, 10**18)
                    assert all(not orders.flow(x, y, w, less) for y in ys)
                    flows += 1
    print("quarter or large bounds test", rows, "optima by separate flow", flows,
          "mismatches", len(failures), failures[:1])
    assert not failures


def adjacent():
    ps = orders.primes(70000)
    last, counts = {}, Counter()
    for p, q in zip(ps, ps[1:]):
        if q-p > 14 or p < 1000:
            continue
        w = (p**8, q**8)
        m, n = p//2, q//2
        low = two_corners(p, q, m, n, w)
        high = two_corners(p, q, m+1, n, w)
        assert low == knots(p, q, m, n, w) and high == knots(p, q, m+1, n, w)
        assert (high > low) == (p % 4 == q % 4)
        counts[p % 4, q % 4] += 1
        last[p % 4, q % 4] = (p, q, round(float(p*(high-low)), 6))
    print("high order increment by mod 4", sorted(counts.items()))
    for key, example in sorted(last.items()):
        print("last with ratio (P/q)^8 and scaled increment", key, example)


if __name__ == "__main__":
    assert __debug__
    small()
    comparisons()
    adjacent()
