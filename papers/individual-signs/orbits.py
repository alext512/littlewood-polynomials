"""Whole-orbit and degree-boundary checks for Sections 5 to 7, Python 3.11+."""
from itertools import permutations
from math import comb
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from digits import Seed


def inversion_sign(v):
    inversions = sum(v[i] > v[j] for j in range(len(v)) for i in range(j))
    return (-1) ** inversions


def word_index(seed, j, y):
    return j + seed.T * sum(x * seed.q**i for i, x in enumerate(y))


def gaps(v, q):
    a = sorted(v)
    return (a[0],) + tuple(a[i] - a[i-1] for i in range(1, len(a))) + (q-1-a[-1],)


def from_gaps(g):
    v = []
    x = 0
    for t in g[:-1]:
        x += t
        v.append(x)
    return tuple(v)


def analytic_target(seed, y, copy, pi):
    """Build the target by independently ranking the sorted slots."""
    D, d = seed.D, seed.d
    order = sorted(range(D), key=lambda i: (y[i], i))
    prefix_order = [i for i in order if i < d]
    ranks = [prefix_order.index(i) for i in range(d)]
    cost = 2 * sum(i * (i-pi[i]) for i in range(d))
    g = gaps(y, seed.q)
    b = g.index(max(g))
    fields = [cost, (b+1)*cost]
    fields += [d*cost + pi[i]-i for i in range(d)]
    fields += [cost*(a+1) for a in ranks]
    fields += [cost*(1+copy//(2*d)**i % (2*d)) for i in range(d)]
    zeros = [i for i in range(1, D) if g[i] == 0]
    assert len(zeros) >= len(fields)
    next_g = list(g)
    for t, i in enumerate(zeros):
        next_g[i] = fields[t] if t < len(fields) else cost
    for i in range(1, D):
        if g[i] and i != b:
            next_g[i] += cost*(seed.H+1)
    next_g[b] = seed.q-1-sum(next_g[:b])-sum(next_g[b+1:])
    assert min(next_g) >= 0 and next_g[b] > seed.H
    out = [None] * D
    for i, val in zip(order, from_gaps(next_g), strict=True):
        out[i] = val
    return tuple(out)


def spaced_free():
    orbits = 0
    points = 0
    for k in (1, 2, 4, 5):
        v = Seed(k)
        d = v.d
        assert comb(d-1, 2) <= k+1 < comb(d, 2)
        # Nonconsecutive values. The unselected positions repeat zero.
        digits = tuple(3**i + i*i for i in range(d))
        slots = tuple(2*i+1 for i in range(d))
        sums = [0] * (comb(d, 2)+1)
        for perm in permutations(digits):
            y = [0] * v.D
            for i, a in zip(slots, perm, strict=True):
                y[i] = a
            site = word_index(v, 0, y)
            val = v(site)
            assert val == inversion_sign(perm)
            points += 1
            for h in range(len(sums)):
                sums[h] += val * site**h
        assert not any(sums[:-1]) and sums[-1] != 0
        orbits += 1
    print("Nonconsecutive free orbits, points, strict cutoffs", orbits, points, orbits)


def whole_orbits():
    v = Seed(4)
    d, q, D = v.d, v.q, v.D
    assert (d, q, D, v.H, v.T) == (4, 134471841, 31, 2116, 3072)
    mid = (q-1)//2
    # The first maximum is internal. It ceases to be largest after a move.
    double = (q-1, 0, mid, 0) + (mid,)*9 + (q-1,)*9 + (0,)*9
    # Just d-1 singletons and exactly 3d+2 zero internal gaps.
    tight = tuple([t*t for t in range(1, 15)]*2 + [300, 555, 987])
    originals = [(0,)*D, (q-1,)*D, double, tight]
    assert len(tight) == D and gaps(tight, q)[1:-1].count(0) == 3*d+2
    assert all(len(y) == D and sum(y.count(x) == 1 for x in y) < d for y in originals)
    seen = set()
    points = transfers = changed_max = 0
    for y in originals:
        for j, a in ((1, -3), (3, 5), (4, -5)):
            assert v.odd(j) == a
            c = (abs(a)-1)//2
            s = 1 if a > 0 else -1
            source = word_index(v, j, y)
            assert v(source) == s
            for copy in range(c):
                delta = [0] * 6
                for pi in permutations(range(d)):
                    z = analytic_target(v, y, copy, pi)
                    assert z == v.encode(y, copy, pi)
                    if pi == tuple(range(d)):
                        assert z == y
                        continue
                    assert len(set(z)) == D
                    if y == double:
                        old = gaps(y, q)
                        new = gaps(z, q)
                        assert old.index(max(old)) != new.index(max(new))
                        changed_max += 1
                    label = (j, tuple(sorted(z[:d])), z[d:])
                    assert label not in seen
                    seen.add(label)
                    base = s * inversion_sign(pi) * inversion_sign(z[:d])
                    flips = 0
                    baseline = [0]*6
                    for p in permutations(z[:d]):
                        u = p + z[d:]
                        # Every arrangement in this orbit must identify the same hit.
                        assert v.decode(u, c) == (y, copy, pi, z)
                        assert v.decode(u, copy) is None
                        i = word_index(v, j, u)
                        oldval = base * inversion_sign(p)
                        actual = v(i)
                        assert actual == (-oldval if u == z else oldval)
                        points += 1
                        flips += actual != oldval
                        for h in range(6):
                            w = i**h
                            baseline[h] += oldval * w
                            delta[h] += (actual-oldval)*w
                    assert flips == 1 and not any(baseline)
                assert delta == [2*s*source**h for h in range(6)]
                transfers += 1
    target = v.encode((0,)*D, 1, (1, 0, 2, 3))
    assert target[:6] == (0, 2, 66, 75, 82, 90)
    peer = target[1:2]+target[0:1]+target[2:]
    assert v.decode(peer, 2) == ((0,)*D, 1, (1, 0, 2, 3), target)
    assert v.value(3, target) == v.value(3, peer) == 1
    for t in (2, 3, 15, 30):
        # Alter a marker, a permutation entry or a redundant gap.
        g = list(gaps(target, q))
        g[t] += 1
        g[-1] -= 1
        assert v.decode(from_gaps(g), 2) is None
    print("Addressed orbits, all orderings, copies, changed maxima", len(seen), points, transfers, changed_max)
    print("Tested moments 0 through 5, malformed packets rejected", 4)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    spaced_free()
    whole_orbits()
