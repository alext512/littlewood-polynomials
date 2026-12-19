"""Exact finite checks for Littlewood polynomials of least length for a prescribed order at one.

Run with Python 3.11+ and assertions enabled. No third-party modules.
The last arithmetic screen is asymptotic. A finite hit does not certify
that the existential part of Theorem 2 is effective at that order.
"""
from collections import Counter
from functools import cmp_to_key
from itertools import product
from math import factorial, isqrt, prod
from fractions import Fraction

K = 300


def odd_powers(limit):
    for p in range(3, limit + 1, 2):
        if all(p % i for i in range(3, isqrt(p) + 1, 2)):
            q = p
            while q <= limit:
                yield p, q, q - q // p
                q *= p


def compare(x, y):
    p, _, d = x
    r, _, e = y
    # Compare d / log(p) with e / log(r).
    left, right = r**d, p**e
    return (left > right) - (left < right)


def graph(k, records):
    """Return a,d with L^d = a, the strict product and the next event."""
    m = 1
    for i, (p, q, d) in enumerate(records):
        x = p**k
        if x < m**d:
            assert i and records[i-1][0]**k > m**records[i-1][2]
            return m, 1, m, i, "level"
        if x <= (m*p)**d:
            return x, d, m, i, "top" if x == (m*p)**d else "jump"
        m *= p
    raise AssertionError("event list too short")


def first_exponent(k, all_powers):
    # For p odd, p^k is never exactly a power of two. Group each
    # factor by the last b for which the strict inequality holds.
    factors = {}
    for p, q, d in all_powers:
        r = (pow(p, k).bit_length() - 1) // d
        if r:
            factors[r] = factors.get(r, 1)*p
    m = prod(factors.values())
    for b in range(1, 2*k+1):
        if m <= 1 << b:
            return b
        m //= factors.get(b, 1)
    raise AssertionError("dyadic bracket not found")


def compulsory(n, k, all_powers):
    # Compare to all odd prime powers, without using the graph order.
    result = 1
    for p, q, d in all_powers:
        x = p**k
        if d * (n.bit_length() - 1) >= x.bit_length():
            continue
        if n**d < x:
            result *= p
    return result


def direct_missing(n, m, k, B, all_powers):
    # First missing powers are detected by divisibility alone.
    assert B*n >= 2*k
    for p, q, d in all_powers:
        if m % q and not m % (q // p):
            x = p**k
            if (B*n // k).bit_length() - 1 >= (x.bit_length() + d - 1)//d:
                continue
            if (B*n)**d < k**d * x:
                return False
    return True


def arithmetic():
    # Beyond 8192, 2^(2q/3) > q^300 by monotonicity of q/log q.
    # This suffices for all direct comparisons at base >= 2.
    # The graph cannot meet an omitted q > 512. Its parameter
    # would exceed f(11), forcing m >= 3*5*7*11 > 2^8.
    # But 8*(2/3)*512 > 300*log_2(512), again by monotonicity.
    assert 2*8192 > 3*K*13 and 8*2*512 > 3*K*9
    all_powers = list(odd_powers(8192))
    seq = sorted(odd_powers(512), key=cmp_to_key(compare))
    assert all(compare(x, y) < 0 for x, y in zip(seq, seq[1:]))
    prefixes = [1]
    for p, _, _ in seq:
        prefixes.append(prefixes[-1]*p)
    assert 11**(2*512) > 512**(3*10)
    # Enclose e by the Taylor series through term six and a geometric tail.
    partial = sum(Fraction(1, factorial(i)) for i in range(7))
    assert 2718 < partial*1000 < (partial+Fraction(8, 7*factorial(7)))*1000 < 2719
    # Plot includes events with v <= 10.5, or p^21 >= exp(2d).
    for end in (2718, 2719):
        plotted = sorted(q for p,q,d in seq if p**21 * 1000**(2*d) >= end**(2*d))
        assert plotted == [3,5,7,9,11,13,17,19,23,29,31,37]
    counts = Counter()
    fixed, screens = [], {4: [], 16: []}
    for k in range(1, K+1):
        a, d, m, j, kind = graph(k, seq)
        counts[kind] += 1
        p, q, e = seq[j]
        assert m == prefixes[j] and m**d <= a <= (m*p)**d
        assert p**(k*d) <= a**e
        if j:
            r, _, h = seq[j-1]
            assert a**h < r**(k*d)
        b = first_exponent(k, all_powers)
        assert 1 << ((b-1)*d) < a <= 1 << (b*d)
        if k == 93:
            assert q == 19 and kind == "jump" and d == 18
        if k == 150:
            assert q == 29 and kind == "level" and seq[j-1][1] == 23
        # A fixed point m' for Section 25 has log m' <= mu, and
        # occurs on or before the strict prefix m. A longer prefix
        # would require the next event to be compulsory at U*m'.
        U = 1 << k.bit_length()
        assert (U*m)**d >= a or compulsory(U*m, k, all_powers) > m
        hits = []
        for i in range(j+1):
            t = prefixes[i]
            n = U*t
            if i:
                r, _, h = seq[i-1]
                if n**h >= r**k:
                    break
            r, _, h = seq[i]
            if n**h < r**k:
                continue
            assert compulsory(n, k, all_powers) == t
            hits.append(t)
            for B in screens:
                ok = (B*n)**h >= k**h * r**k
                assert ok == direct_missing(n, t, k, B, all_powers)
                if ok and 10*U >= 11*k:
                    screens[B].append(k)
        assert len(hits) <= 1
        # Compare with an independent binary search for the first
        # prefix dominating the compulsory product.
        lo, hi = 0, j+1
        while lo < hi:
            mid = (lo+hi)//2
            t = prefixes[mid]
            if compulsory(U*t, k, all_powers) <= t:
                hi = mid
            else:
                lo = mid + 1
        t = prefixes[lo]
        assert hits == ([t] if compulsory(U*t, k, all_powers) == t else [])
        if hits:
            fixed.append(k)
    print("Graph and first dyadic bracket", K, dict(counts))
    print("Figure 93 at 19, 150 between 23 and 29")
    print("Fixed points", len(fixed), "among orders 1 through", K)
    for B, hits in screens.items():
        print("Section 25 arithmetic only, delta 1/10, B", B,
              "hits", len(hits), "last five", hits[-5:])


def cyclic():
    """Check projection, separate shifts and signed reversal by exact sums."""
    cases = 0
    for p, q, _ in odd_powers(81):
        h = q // p
        def pi(v):
            # Return q times the block projection.
            means = [sum(v[a::h]) for a in range(h)]
            return [q*x-h*means[j % h] for j, x in enumerate(v)]
        def step(v):
            return [v[(i-h) % q] - v[i] for i in range(q)]
        def rev(v, c, sign):
            return [sign*v[(c-i) % q] for i in range(q)]
        for trial in range(5):
            v = [((j+3)**(trial+1)+7*trial) % 31 - 15 for j in range(q)]
            x = pi(v)
            # Sum over the q roots and subtract the h nonprimitive roots.
            assert x == [sum((q*(i==j)-h*((i-j) % h == 0))*v[i]
                             for i in range(q)) for j in range(q)]
            assert pi(x) == [q*t for t in x]
            assert pi(step(v)) == step(x)
            for sign in (-1, 1):
                for c in range(q):
                    assert pi(rev(v, c, sign)) == rev(x, c, sign)
                    cases += 1
    print("Exact cyclic projection and reflection comparisons", cases)


def small_exception():
    """Both arithmetic screens pass at 24, but all sign vectors fail."""
    k, n, U, m, B = 6, 24, 8, 3, 4
    powers = list(odd_powers(16*k*k))
    assert n == U*m and U == 1 << k.bit_length() and 10*U >= 11*k
    assert compulsory(n, k, powers) == m
    assert direct_missing(n, m, k, B, powers)

    # Work with complete half-word moment vectors. Negating the second
    # half permutes its choices, so equality tests both halves at once.
    def vectors(start):
        columns = [[(start+j)**h for j in range(12)] for h in range(k)]
        return {tuple(sum(x*y for x, y in zip(v, col)) for col in columns)
                for v in product((-1, 1), repeat=12)}
    left, right = vectors(0), vectors(12)
    assert left.isdisjoint(right)
    print("Order six, length 24: arithmetic passes, half-vector intersection empty",
          len(left), len(right))


def short_strings():
    """Verify the minimum convention on all short strings up to sign."""
    first, symmetric = {}, {}
    total = 0
    for n in range(2, 17, 2):
        for tail in product((-1, 1), repeat=n-1):
            total += 1
            v = (1,) + tail
            k = 0
            while sum(x * j**k for j, x in enumerate(v)) == 0:
                k += 1
            for r in range(1, k+1):
                first.setdefault(r, n)
            if k and all(v[n-1-j] == (-1)**k*v[j] for j in range(n//2)):
                symmetric.setdefault(k, n)
    assert first == symmetric == {1:2, 2:4, 3:8, 4:16}
    print("First positive and exact reflected minima through length 16",
          first, "tested", total, "sign pairs")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for these checks")

    arithmetic()
    cyclic()
    short_strings()
    small_exception()
