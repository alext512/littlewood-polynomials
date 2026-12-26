"""Trace rows and rational two-prime thresholds with an independent flow check."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import accumulate, product
from math import isqrt, log


def primes(stop):
    return [p for p in range(5, stop + 1, 2)
            if all(p % i for i in range(2, isqrt(p) + 1))]


def first(g):
    v = list(g)
    p = len(v)
    for j in range(p):
        if sum(v) % p:
            return j
        v = [x*i % p for i, x in enumerate(v)]
    raise AssertionError("all moments zero")


@cache
def trace_row(p, m):
    # The recurrence evaluates z^j + z^(-j) using only z + z^(-1).
    assert (p-1) % (2*m) == 0 or (p+1) % (2*m) == 0
    g = []
    for x in range(p):
        trace = 4*x-2
        a, b = 2, trace % p
        for j in range(1, m):
            a, b = b, (trace*b-a) % p
        y = 1 if b == 2 else -1 if b == p-2 else 0
        g.append(y if x < 2 else 2*y)
    assert sum(g) == 0 and sum(bool(x) for x in g) == m+1
    assert first(g) == m
    assert sum(v*pow(i, m, p) for i, v in enumerate(g)) % p == 4*m*pow(4, -m, p) % p
    return tuple(g)


@cache
def trigger(p, m, t):
    # A successful pair has b < m. If m > t then 2*l < m.
    # Otherwise 2*l*m < b*p + m, hence l < p.
    return any(2*l*(m-t) + abs(b*p-2*l*t) + b < m
               for b in range(1, m+1) for l in range(1, p+1))


def finite():
    for p in primes(13):
        total = ruled = matched = 0
        for x in product((-2, 0, 2), repeat=p-2):
            a = -1-sum(x)
            if a not in (-1, 1):
                continue
            g = (a, 1) + x
            m = sum(bool(y) for y in g) - 1
            t = first(g)
            total += 1
            if trigger(p, m, t):
                ruled += 1
                assert g == trace_row(p, m)
            if m == t:
                assert g == trace_row(p, m)
                matched += 1
        print("p", p, "all normalized rows", total, "trigger (1)", ruled,
              "all m=t", matched)


def cuts(x, y, w):
    p, q = len(x), len(y)
    u = list(accumulate(sorted(x, reverse=True), initial=0))
    v = list(accumulate(sorted(y), initial=0))
    a, d = 0, 1
    for i, top in enumerate(u):
        for j, bottom in enumerate(v):
            den = i*q + j*p - 2*i*j
            num = w[0]*top*q - w[1]*bottom*p
            if den and num*d > a*den:
                a, d = num, den
    return Fraction(a, d*w[1])


def two_cuts(p, q, m, n, w):
    # Compare with keeping only the two cuts at the counts of entries of size 2.
    def price(i, j):
        return Fraction(2*(w[0]*i*q+w[1]*j*p), w[1]*(i*q+j*p-2*i*j))
    return max(price(m//2, (n-1)//2), price((m-1)//2, n//2))


def flow(x, y, w, price):
    # Aggregate equal values and clear denominators to get integer capacities.
    p, q = len(x), len(y)
    left, right = Counter(x), Counter(y)
    h = len(left)
    size = 2 + h + len(right)
    cap = [[0]*size for _ in range(size)]
    bound = price.numerator*w[1]
    t = price.denominator
    for i, (u, a) in enumerate(left.items(), 1):
        cap[0][i] = a*q*(bound + t*w[0]*u)
        for j, (v, b) in enumerate(right.items(), 1+h):
            cap[i][j] = 2*bound*a*b
    for j, (v, b) in enumerate(right.items(), 1+h):
        cap[j][-1] = b*p*(bound + t*w[1]*v)
    if any(v < 0 for row in cap for v in row):
        return False
    while sum(cap[0]):
        seen, queue = {0: 0}, [0]
        for i in queue:
            for j, value in enumerate(cap[i]):
                if value > 0 and j not in seen:
                    seen[j] = i
                    queue.append(j)
        if size-1 not in seen:
            return False
        j = size-1
        path = []
        while j:
            i = seen[j]
            path.append((i, j))
            j = i
        amount = min(cap[i][j] for i, j in path)
        for i, j in path:
            cap[i][j] -= amount
            cap[j][i] += amount
    return True


def products():
    pairs, small, large = [], [], []
    for a in range(2, 5):
        ps = [p for p in primes(431) if p % (2*a) in (1, 2*a-1)]
        for p, q in zip(ps, ps[1:]):
            m = (p - (1 if p % (2*a) == 1 else -1)) // (2*a)
            n = (q - (1 if q % (2*a) == 1 else -1)) // (2*a)
            if m < 3 or q-p > 14:
                continue
            x, y = trace_row(p, m), trace_row(q, n)
            # Illustrative scales. The thresholds and flow checks use exact rationals.
            ex = max(1, int(p/log(p)))
            for w in ((1, 1), (p**(1+ex), q**(1+ex))):
                orientations = (y, tuple(-v for v in y))
                prices = [cuts(x, v, w) for v in orientations]
                for opt, z in zip(prices, orientations):
                    assert flow(x, z, w, opt)
                    assert not flow(x, z, w, opt - Fraction(1, 10**18))
                short = two_cuts(p, q, m, n, w)
                assert short <= min(prices)
                pairs.append(min(prices) == short)
                if short != min(prices):
                    where = (a, p, q, round(float(Fraction(*w)), 4),
                             float(min(prices)), float(short))
                    (large if Fraction(*w) > Fraction(97, 100) else small).append(where)
    print("rational cut comparisons", len(pairs),
          "orientation checks by exact flow and rejection at 10^-18 lower", 2*len(pairs))
    print("simple formula agree", sum(pairs), "disagree gamma<=.97", len(small),
          "above", len(large))
    if small:
        print("low gamma example", small[0])
    if large:
        print("near equality example", large[0])


def boundary():
    row = (1, 1, -2, 0, 0, 2, 0, 0, 0, 0, 0, -2, 2, 0, -2, 0, 2, 0, -2,
           2, -2, 0, 2, 0, -2, 0, 2, -2, 0, 0, 0, 0, 0, 2, 0, 0, -2)
    assert len(row) == 37 and sum(row) == 0 and sum(bool(x) for x in row) == 17
    assert first(row) == 10 and not trigger(37, 16, 10)
    moment = sum(v*i**10 for i, v in enumerate(row)) % 37
    assert moment == 35
    print("p 37, support 17, first nonzero moment in degree 10, value", moment)


if __name__ == "__main__":
    assert __debug__
    finite()
    count = 0
    for prime in primes(257):
        for m in range(1, prime):
            if (prime-1) % (2*m) and (prime+1) % (2*m):
                continue
            trace_row(prime, m)
            count += 1
    print("trace row checks through 257", count)
    products()
    boundary()
