"""Appendix E, Sections 5 and 7. Local integrality on unequal steps and ownership."""
from fractions import Fraction as Q
from itertools import product
from math import comb, factorial, prod


def vp(x, p):
    assert x
    v = 0
    while x % p == 0:
        v += 1
        x //= p
    return v


def coefficients(strides):
    c = {0: 1}
    for a in strides:
        c = {i: c.get(i-a, 0) - c.get(i, 0) for i in set(c) | {j+a for j in c}}
    return {i: x for i, x in c.items() if x}


def apply(c, f, y, M):
    return sum(v*f(y+i*M) for i, v in c.items())


def integral_at(x, p):
    return x.denominator % p != 0


def factor(rows, p, a):
    powers = [(z, 1+(a-1)//vp(M, p)) for z, M in rows]

    def f(x):
        return Q(prod((x-z)**h for z, h in powers), p**a)

    return f


def compare():
    # A reference, a row shallower at two and a row shallower at three.
    rows = [(0, 2**8*3**8), (1, 2**6*3**14), (2, 2**14*3**6)]
    M = rows[0][1]
    good = nonglobal = outside = den = 0
    for a in [25, 39, 55, 74]:
        f, g = (factor(rows, p, a) for p in (2, 3))

        def poly(x):
            return f(x)+g(x)

        for z, step in rows:
            assert all(poly(z+t*step).denominator == 1 for t in range(-18, 19))
        for b in [1, 2, 5]:
            c = coefficients([6]*b)
            for p in (2, 3):
                selected = [(z, step) for z, step in rows if vp(step, p) <= vp(M, p)]
                assert len(selected) == 2 and selected[0][0] % p != selected[1][0] % p
                for z, step in rows:
                    for t in range(7):
                        y = z+step*t
                        val = apply(c, poly, y, M)
                        if (z, step) in selected:
                            assert integral_at(val, p)
                            assert apply(c, poly, y, step).denominator == 1
                            good += 1
                            nonglobal += val.denominator > 1
                        else:
                            outside += not integral_at(val, p)
                for m in (1, 3, 5, 9):
                    points = [z+t*h for z, h in selected for t in range(m)]
                    R = (m-1)*vp(M, p)+vp(factorial(m-1), p) # early exponent one
                    for y in points:
                        assert sum(vp(y-x, p) for x in points if x != y) <= R
                        den += 1
    assert min(nonglobal, outside) > 0
    print("Z tests", good, "nonintegral but local", nonglobal,
          "local failures outside selected", outside, "Lagrange bounds", den)


def period():
    rows = [(0, 2**3*9), (1, 2**6*9), (2, 2**10*9)]
    # Construct a rational polynomial by finite differences of a cyclic word.
    a = 5
    word = [(-1, 0, 1)[(j//9) % 3] for j in range(27)]
    coeff = []
    v = word[:]
    while any(v):
        assert len(coeff) < 27*a
        coeff.append(v[0])
        v = [(v[(j+1) % 27]-v[j]) % 3**a for j in range(27)]
    g = factor(rows, 2, 79)

    def poly(x):
        return Q(sum(t*comb(x, j) for j, t in enumerate(coeff)), 3**a)+g(x)

    def wave(x):
        return Q(word[x % 27], 3**a)

    # C = (1-X)^2(1-X^2) and V'=2, q=3, difference exponent B=3.
    high = coefficients([1, 1, 2]+[2]*3)
    killed = coefficients([1, 1, 2]+[2]*3+[3]*3)
    alive = local = lost = 0
    for z, M in rows:
        for t in range(5):
            y = z+M*t
            active = -apply(high, wave, y, M)
            assert (active + apply(high, poly, y, M)).denominator == 1
            alive += active.denominator > 1
        for w, step in rows:
            for t in range(5):
                y = w+step*t
                val = apply(killed, poly, y, M)
                assert integral_at(val, 3)
                assert apply(killed, wave, y, M) == 0
                local += 1
                lost += val.denominator > 1
    assert min(alive, lost) > 0
    print("Y tests", local, "nonintegral but local", lost,
          "Q not integral", alive, "cyclic Newton degree", len(coeff)-1)


def cover(rows, primes=(2, 3, 5)):
    masks = set()
    for z, M in rows:
        for p in primes:
            if len({w % p for w, h in rows if vp(h, p) <= vp(M, p)}) < 2:
                masks.add((p, z % p))
                break
        else:
            return z, []
    return None, sorted(masks)


def masks():
    # Lower b2=b3=2, top b5=2, first digit tested at each prime.
    small, D, T = 36, 900, 150
    assert T*small % D == 0
    rows = [(i, T*small*2**(i % 3)*3**((i+2) % 3)) for i in range(12)]
    tried = failures = conflicts = 0
    example = [(0, T*small*9), (1, T*small*4)]
    assert cover(example) == (None, [(2, 0), (3, 1)])
    for bits in product(range(2), repeat=len(rows)):
        selected = [r for r, b in zip(rows, bits) if b]
        if not selected:
            continue
        tried += 1
        ref, pieces = cover(selected)
        if ref is None:
            failures += 1
            assert len(pieces) <= 3
            assert all(any(z % p == a for p, a in pieces) for z, _ in selected)
            conflicts += all(len({z % p for z, _ in selected}) >= 2 for p in [2, 3, 5])
    assert conflicts > 0
    print("reference groups", tried, "covered failures", failures, "joint-only failures", conflicts)
    # First match on overlapping masks. Every old residue has one interval.
    # Check that all types of output at a T-label move together.
    n = 12*D
    domain = {i for i in range(n) if (i % D) % 4 <= i//D < 8 + (i % D) % 5}
    assert all(len({(i+j*T*small) % D for j in range(4)}) == 1 for i in range(D))
    tests = children = 0
    for a, b, c in product(range(2), range(3), range(5)):
        labels = [(2, a), (3, b), (5, c)]
        roles = [next((u for u, (p, z) in enumerate(labels) if j % p == z), 3) for j in range(T)]
        got = {i for i in domain if roles[i % T] == 3}
        for u, (p, z) in enumerate(labels):
            child = [(i-z)//p for i in domain if i % p == z and roles[i % T] == u]
            seen = {}
            for y in child:
                i = z+p*y
                assert i not in got and i in domain
                got.add(i)
                seen.setdefault(y % D, []).append(y//D)
            for v in seen.values():
                assert len(v) == max(v)-min(v)+1
                children += 1
        assert got == domain
        tests += 1
    print("prefix partitions", tests, "child intervals", children)


if __name__ == "__main__":
    compare()
    period()
    masks()
