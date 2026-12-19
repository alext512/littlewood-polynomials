"""Exact checks for the residue obstruction. Run with assertions enabled."""
from collections import Counter
from itertools import product
from math import comb

P = 29
A = {0, 1, 2, 3, 6, 8, 13, 14, 15}
B = {0, 1, 5, 6, 7, 8, 10, 12, 13}
expected = {tuple(sorted(s)) for s in (A, B, set(range(18))-A, set(range(18))-B)}


def test_halves():
    # Match the two length-nine halves by opposite centered moments.
    # Every pair of half strings occurs once in the Cartesian product.
    table = []
    for side in range(2):
        data = {}
        for signs in product((-1, 1), repeat=9):
            distances = [2*(9*side+i)-17 for i in range(9)]
            raw = tuple(sum(s*d**t for s, d in zip(signs, distances)) for t in range(5))
            sig = (raw[0],) + tuple(x % P for x in raw[1:])
            if side:
                sig = (-sig[0],) + tuple((-x) % P for x in sig[1:])
            data[signs] = sig
        table.append(data)
    left, right = table
    counts, matches = [], set()
    for r in range(1, 6):
        x = Counter(q[:r] for q in left.values())
        y = Counter(q[:r] for q in right.values())
        counts.append(sum(x[k]*y[k] for k in x))
    for u, t in left.items():
        for v, q in right.items():
            if t[:4] == q[:4]:
                assert u != v[::-1] and t[4] != q[4]
                matches.add(tuple(i for i, a in enumerate(u+v) if a > 0))
    assert counts == [48620, 1564, 44, 4, 0]
    assert matches == expected
    print("Centered half-table prefix counts", counts)
    print("Positive indices surviving columns 0 through 3", sorted(matches))
    return matches


def col(z, t):
    return sum(comb(j, t)*a for j, a in enumerate(z))


def test_translations(matches):
    # Check every class against the original interval. Construct signs
    # attaining the class sums alone, without requiring the higher moments.
    lifts = 0
    for s in (1, 2):
        d = P**s
        for offset, residue in ((0, 18), (11, 11)):
            lower = d + 2
            q = lower + ((residue-lower) % 2)
            n = P*q + residue
            assert not n % 2
            groups = [list(range(i, n, P)) for i in range(P)]
            assert all(d < len(g) < 2*d for g in groups)
            assert [i for i, g in enumerate(groups) if len(g) % 2] == list(range(offset, offset+18))
            for positive in matches:
                z = [0]*P
                for j in range(18):
                    z[j+offset] = 1 if j in positive else -1
                    assert (n-1-(j+offset)) % P == offset+17-j
                assert sum(z) == 0
                assert all(col(z,t) % P == 0 for t in range(4))
                assert col(z,4) % P in (3, 26)
                if offset == 0 and set(positive) == A:
                    assert [col(z,t) for t in range(5)] == [0,-29,-174,-696,-2236]
                signs = [0]*n
                for g, a in zip(groups,z):
                    assert len(g) >= abs(d*a) and (len(g)-a) % 2 == 0
                    plus = (len(g) + d*a)//2
                    for j, i in enumerate(g):
                        signs[i] = 1 if j < plus else -1
                assert signs != signs[::-1] and sum(signs) == 0
                assert [sum(signs[i::P]) for i in range(P)] == [d*a for a in z]
                lifts += 1
    print("Translated residue vectors with literal class-sum lifts", lifts)


def reduction(w, p, k):
    s, t = divmod(k-1, p-1)
    r = t+1
    folded = [sum(w[i::p]) for i in range(p)]
    power = p**s
    assert all(x % power == 0 for x in folded)
    z = [x//power for x in folded]
    assert sum(z) == 0
    assert all(col(z, j) % p == 0 for j in range(r))
    if all(abs(a) == 1 for a in w):
        for i, a in enumerate(z):
            size = len(w[i::p])
            assert (size-a) % 2 == 0 and power*abs(a) <= size


def test_reduction():
    examples = 0
    primes = (3, 5, 7, 11, 29)
    for n in range(1, 13):
        for w in product((-1, 1), repeat=n):
            h = 0
            while sum(a*j**h for j, a in enumerate(w)) == 0:
                h += 1
                for p in primes:
                    reduction(w, p, h)
                    examples += 1
    # Exercise high multiplicities for which small sign examples do not exist.
    multiples = 0
    for p in primes:
        w = [3,-7,4,0,9,-2]
        for k in range(1, 4*p+1):
            w = [x-y for x, y in zip([0]+w, w+[0])]
            reduction(w, p, k)
            multiples += 1
    print("Checks on signs and higher integer multiples", examples, multiples)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    test_translations(test_halves())
    test_reduction()
    print("All checks passed.")
