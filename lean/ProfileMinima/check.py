"""Independent checks for the integer profile problem at modulus nine.

The lower-bound test constructs the full difference image modulo nine,
then assigns the parity of each coordinate by CRT. It uses no preimage
or matrix from the Lean proof. All arithmetic is integral.
"""
from itertools import product


PARAMS = (
    ((-1, 0, 2), (0, 0, 1), (-1, 0, -1)),
    ((-1, -2, 0), (0, 0, 1), (-1, 0, 1)),
    ((-1, -2, 0), (2, 0, 1), (-1, 0, 1)),
    ((-1, 0, 0), (0, -2, -1), (-1, 0, -3)),
    ((-3, 2, -2), (0, 2, 1), (-3, 2, 1)),
    ((1, -2, 2), (-2, -2, -1), (1, -2, -1)),
)
COSTS = (
    (1, 0, 1),
    (2, 2, 2),
    (1, 4, 1),
    (0, 3, 3),
    (3, 0, 3),
    (6, 3, 3),
)
CENTRAL = (6, 0, 6)
MAXIMA = (1, 2, 4, 3, 3, 6)


def deviation(r, column):
    x, a, b = PARAMS[r][column]
    if r % 2:
        x *= 3
    v = [0]*9
    for i, t in zip((3, 1, 4, 7), (x, 2*a-b, 2*b-a, -a-b)):
        v[i], v[-i] = t, (-1)**r*t
    v[0] = -sum(v)
    assert all(sum(v[j::3]) == 0 for j in range(3))
    return v


def differences(v, k):
    for _ in range(k):
        v = [v[j-1]-v[j] for j in range(9)]
    return v


def preimage(v, k):
    y = v
    for i in range(k):
        assert sum(y) == 0
        # The last coordinate of the initial integral is zero.
        u = [-sum(y[:j+1]) for j in range(9)]
        q, rem = divmod(sum(u), 9)
        assert i+1 == k or not rem
        y = [a-q for a in u]
    assert differences(y, k) == v


def parity(n):
    counts = [0]*9
    for j in range(n):
        counts[j % 9] += 1
    assert n % 2 == 0
    return [t % 2 for t in counts]


def original(x, k, d):
    n = 18 + (d if d % 2 == 0 else d+9)
    middle, = [a for a in range(9) if (2*a+1-n) % 9 == 0]
    v = [x[(a-middle) % 9] for a in range(9)]
    assert [a % 2 for a in v] == parity(n) == parity(n+18)
    assert all(v[(n-1-i) % 9] == (-1)**k*v[i] for i in range(9))
    preimage(v, k)


def upper():
    count = 0
    for k in (*range(6, 60), *range(120, 126), *range(600, 606)):
        t, r = divmod(k, 6)
        s, e = divmod(k, 2)
        scale = 3**(s+e-1)
        leading = 3*scale*(2-e)
        direction = (0, 1, -1) if e else (-2, 1, 1)
        # Recompute the only two normalized projections at small cost.
        possibles = []
        for u in product(range(e-2, 3-e), repeat=3):
            if sum(u) or tuple(x % 2 for x in u) != (0, 1, 1):
                continue
            if not e and len({x % 3 for x in u}) != 1:
                continue
            possibles.append(u)
        assert set(possibles) == {direction, tuple(-x for x in direction)}
        for d in range(9):
            if d % 3:
                c, = [c for c in range(3) if d in (2**c, 9-2**c)]
                v = deviation(r, c)
                y = [scale*direction[j % 3]+3**t*v[j] for j in range(9)]
                assert not any(a % 3 for a in y)
                x = [a//3 for a in y]
                assert 9*max(map(abs, x)) == leading + 3*3**t*COSTS[r][c]
                if r in (1, 3):
                    assert sum(map(abs, x)) == 2*3**s + 3**(t-1)*CENTRAL[c]
            else:
                h = (-1)**k
                m = (3 if r < 2 else 9)*3**(t-1) if d else 0
                x = [m*a for a in (-1-h, 0, -h, 1, 1, h, h, -1, 0)]
                assert 9*max(map(abs, x)) <= leading
                if r in (1, 3):
                    assert sum(map(abs, x)) <= 2*3**s
            original(x, k, d)
            count += 1
    print("Cyclic preimages in original coordinates", count)


def image(r):
    # A basis of rows of triple sums zero uses six signed differences.
    seen = {(0,)*9}
    for i in range(6):
        w = [0]*9
        w[i], w[6+i % 3] = 1, -1
        g = differences(w, 5+r)
        seen = {tuple((a+j*b) % 9 for a, b in zip(x, g))
                for x in seen for j in range(9)}
    assert len(seen) == 3**(7-r)
    return seen


def lower(v, ceiling):
    # Largest permitted coordinate with its fixed residue modulo 18.
    # A triple can sum to zero iff these three maxima sum to a
    # nonnegative multiple of 18.
    cap = sum(ceiling-(ceiling-a) % 18 for a in v)
    assert cap % 18 == 0
    return cap < 0


def cosets():
    counts = []
    total = 0
    for r in range(6):
        offsets = image(r)
        counts.append(len(offsets))
        for c in range(3):
            v = deviation(r, c)
            cost = COSTS[r][c]
            for z in offsets:
                # The only even lift of z mod 9 fixes parity.
                w = [(a+10*b) % 18 for a, b in zip(v, z)]
                charged = w[1::3] if r % 2 else [-a for a in w[::3]]
                assert lower(charged, cost-1)
                if r in (1, 3):
                    assert sum(min(a, 18-a) for a in w[::3]) >= CENTRAL[c]
                total += 1
    print("Image sizes modulo nine", counts)
    print("Unrestricted congruence classes tested", total)
    assert tuple(map(max, COSTS)) == MAXIMA
    print("Largest corrections", MAXIMA)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without optimization.")
    upper()
    cosets()
    print("All checks passed.")
