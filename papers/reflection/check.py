"""Reproduce the finite residue arguments. Python 3.11, stdlib.

The first check chooses positive sets and uses binomial moments.
The second partitions reflected pairs and uses centered powers.
The length checks illustrate only the hypotheses of the asymptotic result.
"""
from collections import Counter
from itertools import combinations
from math import comb

P, M, A = 29, 18, 334639305
witness = (0, 1, 2, 3, 6, 8, 13, 14, 15)


def direct():
    rows = [[comb(i, r) for i in range(M)] for r in range(5)]
    totals = [sum(row) for row in rows]
    survivors = [0] * 5
    possible = {}
    for positive in combinations(range(M), M//2):
        for r, row in enumerate(rows):
            moment = 2*sum(row[i] for i in positive) - totals[r]
            if moment % P:
                if r == 4:
                    possible[positive] = moment % P
                break
            survivors[r] += 1
    assert survivors == [48620, 1564, 44, 4, 0]
    assert set(possible.values()) == {3, 26}
    assert [2*sum(row[i] for i in witness) - sum(row) for row in rows] == [
        0, -29, -174, -696, -2236]
    print('survivors including moment of index', survivors)
    for pos, value in possible.items():
        print('fourth remainder', value, 'positive entries', pos)
    return set(possible)


def centered():
    # Coordinates are +1,-1,+3,-3,...,+17,-17. For each pair choose
    # ++, --, +- or -+, and update the centered moments through index four.
    # Keep only prefixes admitting final balance.
    distances = list(range(1, M, 2))
    hits = set()
    tally = Counter()

    def visit(j, balance, u, v, t, w, pos):
        if abs(balance) > len(distances)-j:
            return
        if j == len(distances):
            if (u % P, v % P, t % P) == (0, 0, 0):
                assert w % P
                hits.add(tuple(sorted(pos)))
                tally[w % P] += 1
            return
        d = distances[j]
        left, right = (17-d)//2, (17+d)//2
        visit(j+1, balance+1, u, v+d*d, t, w+d**4, pos+(left, right))
        visit(j+1, balance-1, u, v-d*d, t, w-d**4, pos)
        visit(j+1, balance, u+d, v, t+d**3, w, pos+(right,))
        visit(j+1, balance, u-d, v, t-d**3, w, pos+(left,))

    visit(0, 0, 0, 0, 0, 0, ())
    print('centered half fourth-power remainders', sorted(tally.items()))
    return hits


def lift(possibilities):
    for remainder, offset in ((18, 0), (11, 11)):
        for pos in possibilities:
            z = [0]*P
            for i in range(M):
                z[i+offset] = 2*(i in pos)-1
            assert sum(z) == 0
            assert all((z[j]-(remainder % 2)-(j < remainder)) % 2 == 0
                       for j in range(P))
            assert all(sum(x*comb(j, t) for j, x in enumerate(z)) % P == 0
                       for t in (1, 2, 3))
            assert sum(x*comb(j, 4) for j, x in enumerate(z)) % P
            reflected = [z[(remainder-1-i) % P] for i in range(P)]
            assert z != reflected and z != [-x for x in reflected]
    # The mod-7 application, n = 1 mod 7.
    v = [0] + [1 if i in (1, 2, 4) else -1 for i in range(1, 7)]
    assert sum(v) == 0
    assert all(sum(z*comb(i, t) for i, z in enumerate(v)) % 7 == 0
               for t in (1, 2))


def parameters():
    # (ell - 1)/log ell < 28/log(29) precisely at smaller primes.
    # Check the minimal exponents needed in a(29) using integer powers.
    assert A == 9*5*7*11*13*17*19*23
    for ell in (3, 5, 7, 11, 13, 17, 19, 23):
        u, y = 1, A
        while y % ell == 0:
            y //= ell
            u *= ell
        assert P**((u//ell)*(ell-1)) < ell**28 < P**(u*(ell-1))
    assert pow(2, 14, P) == P-1
    assert [j for j in range(28) if A*2**j % P in (11, 18)] == [0, 14]
    assert 2**28 < P**16
    # One integer length in the central band for each of the sample s.
    # No claim about the order at these particular finite lengths.
    for s in range(12, 201):
        k, scale = 28*s+4, P**(s+1)
        step = A * 2**((k+199).bit_length())
        for residue in (11, 18):
            r = residue * pow(step, -1, P) % P
            lo = (4*scale+2)//3
            q = (lo+step-1)//step
            n = step*(q+(r-q) % P)
            assert n % A == 0 and n % P == residue
            assert n & -n >= k+200
            assert 4*scale <= 3*n <= 5*scale
    print('length hypotheses', 2*(201-12), 'examples')


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for these checks")

    family = direct()
    assert family == centered()
    lift(family)
    parameters()
