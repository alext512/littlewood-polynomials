"""Short signed multisets, the character transform and the joint cut at mass two."""

from fractions import Fraction
from itertools import combinations_with_replacement
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import orders


def character(p):
    squares = {x*x % p for x in range(1, p)}
    return [0]+[1 if x in squares else -1 for x in range(1, p)]


def maximal(p, r):
    # Orient the two odd sites by negation. All further copies occur in pairs.
    # Shared entries can cancel. We take the running maximum over 1,...,r.
    posend = (0,) if r % 2 else (0, 1)
    negend = (1,) if r % 2 else ()
    table = [[pow(x, k, p) for x in range(p)] for k in range(1, r)]

    def emit(side):
        for u in combinations_with_replacement(range(p), (r-len(side))//2):
            yield bytes((sum(row[x] for x in side)+2*sum(row[x] for x in u)) % p
                        for row in table), u

    # A longest common prefix is realized at the boundary between two sides.
    data = [(a, 0, b) for a, b in emit(posend)]
    data.extend((a, 1, b) for a, b in emit(negend))
    data.sort()
    sol = 0
    z = None
    for (a, e, u), (b, f, v) in zip(data, data[1:]):
        if e == f:
            continue
        s = next((k for k in range(1, r) if a[k-1] != b[k-1]), r)
        if s > sol:
            sol = s
            pos, neg = (v, u) if e else (u, v)
            z = [0]*p
            for x in posend+pos+pos:
                z[x] += 1
            for x in negend+neg+neg:
                z[x] -= 1
            assert sum(z) == 0 and [x for x, v in enumerate(z) if v % 2] == [0, 1]
            assert sum(map(abs, z)) <= 2*r
            if sol == r:
                break
    assert 0 < sol <= r and orders.first(z) == sol
    return sol, z, len(data)


def check():
    count = tests = below = 0
    holes, bad = [], []
    for p in (17, 19, 23, 29, 31, 37, 41, 43):
        q = next(x for x in orders.primes(p+40) if x > p)
        c, d = character(p), character(q)
        y = [d[i]-d[i-1] for i in range(q)]
        assert orders.first(y) == q//2+1
        highest = 0
        values = []
        for r in range(1, 9):
            u, v, k = maximal(p, r)
            count += k
            if u > highest:
                highest, z = u, v
            s = highest
            values.append(s)
            assert (s == r) == ((p-1) % (2*r) == 0 or (p+1) % (2*r) == 0)
            if s < r-1:
                holes.append((p, r, s))
            g = [sum(x*c[i-a] for a, x in enumerate(z)) for i in range(p)]
            assert sum(g) == 0 and [i for i, x in enumerate(g) if x % 2] == [0, 1]
            assert orders.first(g) == p//2+s
            assert sum(x*x for x in g) == p*sum(x*x for x in z)
            a = sum(map(abs, z))//2
            assert max(map(abs, g)) <= 2*a
            below += int(max(map(abs, g)) < 2*a)
            if a >= 2:
                target = Fraction(49*a, 25)
                lower = orders.cuts(g, y, (49, 50))
                assert (lower <= target) == orders.flow(g, y, (49, 50), target)
                if lower > target:
                    bad.append([p, r, float(lower), float(target)])
                tests += 1
        print("J", p, values)
    print("positive and negative multisets", count, "deficits larger than 1", holes)
    print("selected g with height below mass bound", below, "of", 64,
          "test tables", tests, "excesses", bad)
    assert not bad


def two():
    # Difference of the two sides of the cut at gamma=49/50.
    worst = (Fraction(-1), None)
    count = 0
    ps = orders.primes(3000)
    for p, q in zip(ps, ps[1:]):
        if p < 7:
            continue
        z = (p+1)//2
        c = character(p)
        row = [c[i]+c[i-1]-2*c[i-z] for i in range(p)]
        assert sum(row) == 0 and sum(x*x for x in row) == 6*p
        for sign in (-1, 1):
            head = sum(max(0, q*sign*x-2*(q-1)) for x in row)
            gap = Fraction(49*head, 50*q*p) - Fraction((196-100)*(q+1), 200*q)
            worst = max(worst, (gap, p))
            count += 1
    print("second step cuts tested", count, "largest excess", worst)
    assert worst[0] <= 0


if __name__ == "__main__":
    assert __debug__
    two()
    check()
