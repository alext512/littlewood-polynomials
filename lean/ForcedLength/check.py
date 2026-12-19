"""Exact integer checks for the least-length arithmetic. Python 3.11+."""
from math import prod, comb
from itertools import product
from collections import Counter

K = 96


def build(limit):
    # A sieve, recording literal odd prime powers and their exponents.
    # Retain exactly the rows that can reach sqrt(2) at the largest order.
    seen = bytearray(limit + 1)
    rows = []
    for p in range(3, limit + 1, 2):
        if seen[p]:
            continue
        for i in range(p*p, limit + 1, 2*p):
            seen[i] = 1
        a, q, d = 1, p, p-1
        threshold = (p**(2*K)).bit_length()
        while q <= limit:
            assert 2*q <= 3*d and p <= q and d >= p-1
            if d < threshold:
                rows.append((p, a, q, d))
            elif q > 16*K*K:
                assert d >= threshold
            q, d, a = q*p, d*p, a+1
    assert all(q <= 16*K*K for _, _, q, _ in rows)
    return rows


def bisect(lo, hi, test):
    assert test(hi)
    while lo < hi:
        b = (lo + hi) // 2
        if test(b):
            hi = b
        else:
            lo = b+1
    return lo


def active(rows, k):
    return [(p, a, q, d, p**k) for p, a, q, d in rows
            if d < (p**(2*k)).bit_length()]


def price(n, d, bound):
    # Truncate *before* powering up large arguments.
    return (n.bit_length()-1)*d < bound.bit_length() and n**d < bound


def factors(events, n):
    return prod(p for p, _, _, d, bound in events if price(n, d, bound))


def root_products(events, a, b):
    # At z = a^(1/b), return the two sides of the completed graph
    # after exponentiating the weight sums. No real logarithms.
    low = high = 1
    for p, _, _, d, bound in events:
        # Comparison by bit lengths where these alone separate the sides.
        if (a.bit_length()-1)*d >= bound.bit_length()*b:
            continue
        left, right = a**d, bound**b
        if left <= right:
            high *= p
            if left < right:
                low *= p
    return low, high


def crossing(events, k):
    # Search for the first feasible integer. The real crossing is
    # either that integer or a jump in the preceding unit interval.
    at = lambda n: factors(events, n)
    assert at(1 << k) == 1
    z = bisect(2, 1 << k, lambda n: at(n) <= n)
    assert at(z-1) > z-1
    answers = set()
    for a, b in [(z, 1)] + [(w, d) for _, _, _, d, w in events
                            if price(z-1, d, w) and not price(z, d, w)]:
        lo, hi = root_products(events, a, b)
        if lo**b <= a <= hi**b:
            answers.add((a, b, lo, hi))
    assert answers
    r, s, lo, hi = min(answers, key=lambda x: x[1])
    assert all(a**s == r**b for a, b, _, _ in answers)
    j = bisect(1, k, lambda b: at(1 << b) <= 1 << b)
    assert 1 << ((j-1)*s) < r <= 1 << (j*s)
    assert 1 << (j-1) < z <= 1 << j
    return "level" if lo == hi else "endpoint" if r in (lo**s, hi**s) else "interior"


def fixed(events, k):
    # Decreasing map has at most one fixed point, including even candidates.
    U = 1 << k.bit_length()
    f = lambda m: factors(events, U*m)
    m = bisect(1, 1 << k, lambda t: f(t) <= t)
    if f(m) != m:
        assert m > 1 and f(m-1) > m-1
        return None
    n = U*m
    assert m % 2 == 1 and n >= 2*k and n & -n == U
    for _, _, q, d, w in events:
        assert (m % q == 0) == price(n, d, w)
    # First missing powers by valuations and by immediate predecessor.
    primes = {p for p, *_ in events}
    miss = {}
    for p in primes:
        q = p
        while n % q == 0:
            q *= p
        miss[p] = q
        assert m % q and m % (q//p) == 0
    def passes(B):
        ok = full = True
        for p, _, q, d, w in events:
            if d >= w.bit_length():  # automatic since B*n/k >= 2
                continue
            if (B*n)**d < k**d*w:
                if q == miss[p]:
                    ok = False
                if m % q:
                    full = False
        assert ok == full
        return ok
    assert passes(2*k)
    least = bisect(1, 2*k, passes)
    assert least == 1 or not passes(least-1)
    return k, n, least


def signs(rows):
    # Evaluate all binary choices, including both global signs.
    # Orders by repeated division by X-1, reflected exact orders
    # by literal reversal. Compare with power sums independently.
    ordinary, symmetric, profiles = {}, {}, Counter()
    seen = 0
    powers = {k: active(rows, k) for k in range(1, 17)}
    for n in range(1, 17):
        for bits in range(1 << n):
            seen += 1
            s = [2*((bits >> j)&1)-1 for j in range(n)]
            f, v = s, 0
            while sum(f) == 0:
                q = []
                acc = 0
                for c in f[:-1]:
                    acc -= c
                    q.append(acc)
                assert acc == f[-1]
                f, v = q, v+1
            profiles[v] += 1
            if not v:
                continue
            assert v < (n & -n)
            for h in range(v+1):
                moment = sum(c*j**h for j,c in enumerate(s))
                assert (moment == 0) == (h < v)
            for k in range(1, v+1):
                ordinary.setdefault(k, n)
                assert n % ((1 << k.bit_length())*factors(powers[k], n)) == 0
            if s[::-1] == [(-1)**v*c for c in s]:
                symmetric.setdefault(v, n)
    assert ordinary == symmetric == {1:2, 2:4, 3:8, 4:16}
    print("All sign strings, orders and first minima", seen, sorted(profiles.items()), ordinary)


def reflected_zero(k, n):
    # All reflected choices with order at least k. The centered moment of
    # parity opposite to k vanishes identically; in the other parity each
    # mirrored pair contributes twice its left term.
    assert n % 2 == 0
    powers = list(range(k % 2, k, 2))
    t = n//2
    def sums(i, j):
        partial = [tuple(0 for _ in powers)]
        for a in range(i, j):
            y = [(2*a + 1 - n)**h for h in powers]
            partial = [tuple(x + c*v for x, v in zip(row, y)) for row in partial for c in (-1, 1)]
        return Counter(partial)
    l, r = sums(0, t//2), sums(t//2, t)
    return sum(c*r[tuple(-x for x in row)] for row, c in l.items())


def binomial_split():
    # A second check of the boundary example. Expand at X = 1 directly.
    # Split into even and odd free indices rather than contiguous halves.
    def signatures(start):
        cols = [tuple(comb(i, h) + comb(47-i, h) for h in range(8)) for i in range(start, 24, 2)]
        return {tuple(sum(t*c[h] for t, c in zip(s, cols)) for h in range(8))
                for s in product((-1, 1), repeat=len(cols))}
    even, odd = signatures(0), signatures(1)
    assert len(even) == len(odd) == 4096
    assert all(tuple(-x for x in q) not in odd for q in even)


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    rows = build(32*K*K)
    kinds, hits = Counter(), []
    for k in range(1, K+1):
        events = active(rows, k)
        assert events and max(q for _,_,q,_,_ in events) <= 16*k*k
        kinds[crossing(events, k)] += 1
        a = fixed(events, k)
        if a:
            hits.append(a)
    assert all(kinds[t] for t in ("endpoint", "level", "interior"))
    # A row on the equality boundary is absent on the strict side.
    edge = active(rows, 2)
    assert factors(edge, 3) == 1 and root_products(edge, 3, 1) == (1, 3)
    p, _, _, d, w = next(e for e in edge if e[2] == 3)
    assert 6**d == 2**d * w and p == 3
    print("Orders and exact graph cases", K, sorted(kinds.items()))
    print("Fixed integer products, least B distribution", len(hits), sorted(Counter(t[2] for t in hits).items()))
    print("First fixed triples (order, length, least B)", hits[:8])
    signs(rows)
    for k in range(1, 6):
        assert reflected_zero(k, 2**k) == 2
    # At k=8, U=16, m=3, B=5. The dyadic slack is met with delta=1.
    # This is deliberately a small order outside any eventuality guarantee.
    assert (8, 48, 5) in hits
    assert reflected_zero(8, 48) == 0
    binomial_split()
    print("Order 8, length 48, B=5 passes both integer tests with no reflected witness")
    print("All checks passed.")


if __name__ == "__main__":
    main()
