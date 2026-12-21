"""Independent finite table for the length problem, prime 31.

Python 3.11+, no packages. The table concerns integer blocks, not sign
realization. Run with assertions enabled. Use --short for the four rows
that determine the symmetry gap, or no arguments for the entire table.
"""
from itertools import product
from math import comb, prod
import sys
import time

# Maximal admissible s, capped at 30, zero for an empty row.
ALL = (3, 6, 14, 16, 18, 18, 22, 21, 23, 23, 22,
       24, 25, 26, 26, 27, 30, 28, 30, 27, 30, 30)
NEG = (3, 5, 13, 15, 17, 17, 19, 21, 23, 21, 21,
       23, 25, 25, 25, 27, 29, 27, 29, 27, 29, 29)
POS = (0, 6, 12, 16, 18, 18, 22, 20, 22, 22, 22,
       24, 24, 26, 26, 26, 30, 28, 30, 26, 30, 30)
SEED = (1,-1,-3,-3,1,-1,-3,3,1,3,3,1,3,1,3,-3,1,-3,1,-3,
        -2,-2,2,0,0,2,-4,0,2,-2,2)
P = 31


def shape(h):
    # Rotate the odd entries into positions 0 through w-1.
    r = 14*h % 62
    w = min(r, 62-r)
    cap = (134980*h)//100000
    assert cap == (134981*h)//100000
    return w, cap


def bins(z, i):
    return sum(comb(j, i)*v for j, v in enumerate(z)) % P


def turn(z, w):
    return tuple(z[(w-1-i) % P] for i in range(P))


def verify(z, h, s, flag):
    w, cap = shape(h)
    assert len(z) == P and sum(z) == 0
    assert all(abs(v) <= cap and v % 2 == (i < w) for i, v in enumerate(z))
    assert all(bins(z, i) == 0 for i in range(s))
    if flag:
        assert turn(z, w) == tuple(flag*x for x in z)


def lagrange(x, nodes):
    """Weights for evaluating a degree < len(nodes) polynomial at x."""
    return tuple(prod((x-t)*pow(y-t, -1, P) % P
                      for t in nodes if t != y) % P for y in nodes)


def half(rows, choices):
    # Iteration order agrees with product(*choices).
    vecs = [(0,)*len(rows)]
    for column, values in zip(zip(*rows), choices):
        contrib = [tuple(x*a % P for a in column) for x in values]
        vecs = [tuple((a+b) % P for a, b in zip(u, v))
                for u in vecs for v in contrib]
    return vecs


def match(rows, choices, permitted):
    """Find all input tuples whose dot products pass each row modulo P.

    Save the right half as a bit set per row and residue. A left tuple
    needs one intersection across all rows. Chunk the left tuple list
    into a prefix and suffix to limit memory.
    """
    if not rows:
        yield from product(*choices)
        return
    cut = len(choices)
    while cut and prod(map(len, choices[cut-1:])) <= 70000:
        cut -= 1
    small = 0
    while prod(map(len, choices[small:cut])) > 8192:
        small += 1
    right = choices[cut:]
    values = half([v[cut:] for v in rows], right)
    size = len(values)
    full = (1 << size)-1
    masks = []
    for i, targets in enumerate(permitted):
        bits = [bytearray((size+7)//8) for _ in range(P)]
        for j, vector in enumerate(values):
            bits[vector[i]][j//8] |= 1 << (j % 8)
        pattern = [int.from_bytes(b, 'little') for b in bits]
        # Distinct residues give disjoint masks.
        masks.append([sum(pattern[(v-a) % P] for v in targets)
                      for a in range(P)])
    right_words = list(product(*right))
    del values
    prefix = half([r[:small] for r in rows], choices[:small])
    suffix = half([r[small:cut] for r in rows], choices[small:cut])
    tails = list(product(*choices[small:cut]))
    for head, x in zip(product(*choices[:small]), prefix, strict=True):
        for tail, y in zip(tails, suffix, strict=True):
            candidates = full
            for mask, a, b in zip(masks, x, y):
                candidates &= mask[(a+b) % P]
                if not candidates:
                    break
            while candidates:
                low = candidates & -candidates
                yield head + tail + right_words[low.bit_length()-1]
                candidates -= low


def solutions(h, s, flag):
    """All capped blocks. flag=0 imposes no reversal. Others are ±1."""
    w, C = shape(h)
    assert 1 <= s <= 30 and C < P
    slots = list(range(P))
    if flag:
        slots = [j for j in slots if j < (w-1-j) % P
                 or (flag == 1 and j == (w-1-j) % P)]
    # At flag -1 the omitted fixed entry must be an even zero.
    assert ((w-1)*16 % P) >= w
    def allowed(j):
        return tuple(v for v in range(-C, C+1) if v % 2 == (j < w))
    def coord(j):
        return (2*j-w+1) % P
    def node(j):
        return (coord(j)**(2 if flag else 1)) % P
    def factor(j):
        return coord(j) if flag == -1 else 1
    dimension = 31-s
    if flag:
        dimension = (dimension+(flag == 1))//2
    slots.sort(key=lambda i: len(allowed(i)))
    init, rest = slots[:dimension], slots[dimension:]
    nodes = [node(i) for i in init]
    assert len(set(map(node, slots))) == len(slots)
    coeff = [tuple(a*factor(i)*pow(factor(j), -1, P) % P
                   for a, j in zip(lagrange(node(i), nodes), init, strict=True))
             for i in rest]
    choices = [allowed(j) for j in init]
    dec = [{v % P: v for v in allowed(i)} for i in rest]
    assert all(len(d) == len(allowed(i)) for d, i in zip(dec, rest))
    for free in match(coeff, choices, dec):
        z = [0]*P
        for j, v in zip(init, free, strict=True):
            z[j] = v
        for j, row, decode in zip(rest, coeff, dec, strict=True):
            z[j] = decode[sum(x*y for x, y in zip(row, free)) % P]
        if flag:
            for j in slots:
                z[(w-1-j) % P] = flag*z[j]
        if sum(z) == 0:
            verify(z, h, s, flag)
            yield tuple(z)


def run(short):
    if not __debug__:
        raise RuntimeError("Run without -O so that checks are enabled")
    start = time.process_time()
    # At h=1, s=1 and negative reflection there are seven free odd
    # entries and no remaining interpolation rows. Each word must occur.
    expected = {bits + tuple(-x for x in reversed(bits)) + (0,)*17
                for bits in product((-1, 1), repeat=7)}
    actual = list(solutions(1, 1, -1))
    assert len(actual) == 128 and set(actual) == expected
    assert list(match([], [], [])) == [()]
    assert list(match([], [(1,), ()], [])) == []
    print('h  odd  cap   any   minus   plus')
    for h, row in enumerate(zip(ALL, NEG, POS, strict=True), 1):
        if short and h > 4:
            break
        w, C = shape(h)
        best = row[0]
        if h == 3:
            orb = {tuple(sign*v for v in z) for sign in (-1, 1)
                   for z in (SEED, turn(SEED, w))}
            got = list(solutions(h, 14, 0))
            assert len(got) == 4 and set(got) == orb
            assert sorted(bins(z, 14) for z in got) == [2, 2, 29, 29]
            assert all(turn(z, w) not in (z, tuple(-x for x in z)) for z in got)
            assert best == 14
        elif best < 30:
            assert next(solutions(h, best+1, 0), None) is None
        for flag, target in zip((-1, 1), row[1:]):
            if target:
                assert next(solutions(h, target, flag), None) is not None
            if target < best:
                assert next(solutions(h, target+1, flag), None) is None
        if best > max(row[1:]) and h != 3:
            assert next(solutions(h, best, 0), None) is not None
        assert best >= max(row[1:])
        print(f'{h:2d} {w:4d} {C:4d} {best:5d} {row[1]:7d} {row[2]:6d}', flush=True)
    print('verified', time.process_time()-start, 'CPU seconds')


if __name__ == '__main__':
    run('--short' in sys.argv)
