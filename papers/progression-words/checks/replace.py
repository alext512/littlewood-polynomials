"""Part C. Exact finite tests of replacement and summation by parts."""
from collections import Counter
from itertools import product
import sys

if not __debug__:
    sys.exit("Run without -O so that all tests are enabled.")


def tri(m):
    return m * (m - 1) // 2


def records(n):
    """Count subsets by cardinality and zero-based sum. Keep one per pair."""
    dist = Counter({(0, 0): 1})
    for j in range(n):
        dist.update({(m + 1, t + j): b for (m, t), b in dist.items()})
    assert sum(dist.values()) == 1 << n
    result = {}
    for m in range(n + 1):
        for t in range(tri(n) + 1):
            excess = t - tri(m)
            assert ((m, t) in dist) == (0 <= excess <= m * (n - m))
            if (m, t) not in dist:
                continue
            q, r = divmod(excess, m) if m else (0, 0)
            w = [0] * n
            for j in range(m):
                a = q + j + int(j >= m - r)
                assert w[a] == 0
                w[a] = 1
            runs = 1 + sum(x != y for x, y in zip(w, w[1:]))
            assert runs <= 5 and sum(w) == m
            assert sum(i * x for i, x in enumerate(w)) == t
            result[m, t] = dist[m, t], w, runs
    return result


def compare():
    cases = originals = changed = peak = last = 0
    for h in range(2, 33, 2):
        data = records(h)
        m = h // 2
        for (u, t), (a, even, r) in data.items():
            if u != m:
                continue
            for (v, s), (b, odd, q) in data.items():
                if v != m or 2 * (2 * t + 2 * s + m) != tri(2 * h):
                    continue
                f = [2 * x - 1 for pair in zip(even, odd) for x in pair]
                assert not sum(f[::2]) and not sum(f[1::2])
                for start, step in [(5, 9), (123, -7)]:
                    for j in (0, 1):
                        assert not sum(x * (start + step * i)**j
                                       for i, x in enumerate(f))
                cases += 1
                last += h == 32
                originals += a * b
                changed += a * b - 1
                peak = max(peak, r + q)
    assert (cases, last, peak) == (1512, 257, 10)
    assert originals == 4115651174805964 and changed == originals - cases
    print("balanced parity and two ordinary moments at lengths 4..64 by 4")
    print("tables", cases, "last length", last, "original words", originals,
          "changed by canonical replacements", changed, "peak runs", peak)
    count, new, _ = records(6)[2, 5]
    assert count == 3 and not new[0] and not new[5]
    print("two out of six, sum 5, canonical", "".join(map(str, new)),
          "loses site zero from 100001")


def variation():
    count = tight = 0
    for m in range(2, 12):
        for x in product((-2, 3), repeat=m):
            peak = [0, 0]
            prefix = [0, 0]
            for j, v in enumerate(x):
                prefix[j % 2] += v
                peak[j % 2] = max(peak[j % 2], abs(prefix[j % 2]))
            for a, b, c in [(1, -2, 3), (0, 2, -1), (-5, 1, 2),
                            (-1, 0, 1), (1, 0, 0)]:
                u = [m * (a + (-1)**j * c) + b * j for j in range(m)]
                value = sum(v * w for v, w in zip(u, x))
                cost = 0
                for r in (0, 1):
                    y = u[r::2]
                    variation = sum(abs(v - w) for v, w in zip(y, y[1:]))
                    cost += peak[r] * (abs(y[-1]) + variation)
                assert abs(value) <= cost
                count += 1
                tight += abs(value) == cost
    assert (count, tight) == (20460, 2330)
    print("summation by parts controls", count, "tight", tight)


if __name__ == "__main__":
    compare()
    variation()
