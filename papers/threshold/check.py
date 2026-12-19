"""Check residue costs using cyclic differences, integer operations only.

No cyclotomic-field computations. Only the finite claims of the threshold
formula are tested. This program does not construct Littlewood polynomials.
"""
from itertools import product

# Columns for n congruent to ±1, ±2, ±4 modulo 9. Rows for k modulo 6.
# (central parameter, a, b). The central parameter is y in odd rows.
choices = (
    ((-1, 0, 2), (0, 0, 1), (-1, 0, -1)),
    ((-1, -2, 0), (0, 0, 1), (-1, 0, 1)),
    ((-1, -2, 0), (2, 0, 1), (-1, 0, 1)),
    ((-1, 0, 0), (0, -2, -1), (-1, 0, -3)),
    ((-3, 2, -2), (0, 2, 1), (-3, 2, 1)),
    ((1, -2, 2), (-2, -2, -1), (1, -2, -1))
)
costs = ((1, 0, 1), (2, 2, 2), (1, 4, 1), (0, 3, 3), (3, 0, 3), (6, 3, 3))


def divides(seq, k):
    """Test membership in (X-1)^k at X^9=1 by integral antidifferences."""
    for order in range(k):
        if sum(seq):
            return False
        if order+1 == k:
            return True
        # The free constant sets the next sum to zero.
        v = 0
        row = []
        for x in seq:
            v -= x
            row.append(v)
        adjust, rem = divmod(sum(row), len(row))
        if rem:
            return False
        seq = [x-adjust for x in row]
    return True


def triple(a, b):
    return [2*a-b, 2*b-a, -a-b]


def centered(k, D):
    q = k//2
    sign = (-1)**k
    M = (0, 3**q, -3**q) if k % 2 else tuple(i*3**(q-1) for i in (-2, 1, 1))
    v = [0]*9
    x, a, b = D
    v[3] = 3*x if k % 2 else x
    v[6] = sign*v[3]
    v[0] = -v[3]-v[6]
    for i, t in zip((1, 4, 7), triple(a, b)):
        v[i], v[-i] = t, sign*t
    row = [M[i % 3]//3 + 3**(k//6-1)*v[i] for i in range(9)]
    assert [sum(row[i::3]) for i in range(3)] == list(M)
    return row, v


def check_rows():
    count = 0
    for t in (1, 2, 3, 6, 11, 40, 100):
        for r, idx in product(range(6), range(3)):
            k, w = 6*t+r, 2**idx
            row, v = centered(k, choices[r][idx])
            assert divides(row, k)
            assert all(row[-j] == (-1)**k * row[j] for j in range(9))
            for n in (w, 9-w):
                center = (5*(n-1)) % 9
                assert all((row[i]-n-((center+i) % 9 < n)) % 2 == 0
                           for i in range(9))
                count += 1
            if r % 2:
                c = max(v[i] for i in (1, 4, 7))
            else:
                c = -min(v[::3])
            assert c == costs[r][idx]
            if r in (1, 3):
                assert sum(map(abs, v[::3])) == (6, 0, 6)[idx]
    print('cyclic checks including both translated cases', count)


def key_triple(x):
    return x[0] % 2, x[1] % 2, x[2] % 2


def moment_key(row, k):
    """Additive membership key on sum-zero triples combined to length 9.

    On the rational space of zero-sum rows division by X-1 is unique.
    Iterating k-1 times must give an integer vector, at which point we can
    take the last antidifference with no condition on its sum.
    """
    assert sum(row) == 0
    modulus = 9**(k-1)
    for _ in range(k-1):
        height, sums = 0, []
        for v in row:
            height -= v
            sums.append(height)
        tot = sum(sums)
        row = [(9*y-tot) % modulus for y in sums]
        # Here modular representatives alone would lose the sum-zero
        # condition as an integer identity, but the next map is linear.
    return tuple(i % modulus for i in row)


def unrestricted(k, n, alternating):
    """Test sharpness with no reflection constraint on the three triples."""
    r, t = k % 6, k//6
    m = 9**(k-1)
    center = (5*(n-1)) % 9
    base = centered(k, (0, 0, 0))[0]
    target = moment_key(base, k)
    maps = []
    for i in range(3):
        data = {}
        parity = [(n+((center+j) % 9 < n)-base[j]) % 2 for j in range(i, 9, 3)]
        # Free triples can be reduced modulo 18 in both parameters.
        # On a charged triple an improvement has cost at most six, which
        # forces |a| and |b| <= 6 by recovering them from differences.
        for a, b in product(range(-9, 9), repeat=2):
            V = triple(a, b)
            if list(key_triple(V)) != parity:
                continue
            row = [0]*9
            row[i::3] = [3**(t-1)*v for v in V]
            key = moment_key(row, k)
            if alternating:
                score = sum(map(abs, V)) if i == 0 else 0
            elif r % 2 == 0:
                score = -min(V) if i == 0 else 0
            else:
                score = (0, max(V), -min(V))[i]
            data[key] = min(score, data.get(key, 999))
        maps.append(data)
        for j in (0, 1):
            row = [0]*9
            row[i::3] = [3**(t-1)*v for v in triple(18*j, 18*(1-j))]
            assert divides(row, k)
    best = 999
    for A, c in maps[0].items():
        for B, d in maps[1].items():
            C = tuple((-a-b-z) % m for a, b, z in zip(A, B, target))
            best = min(best, max(c, d, maps[2].get(C, 999)))
    return best


def minimums():
    for t in (1, 4):
        for r in range(6):
            row = tuple(unrestricted(6*t+r, n, False) for n in (1, 2, 4))
            assert row == costs[r], (t, r, row)
            if t == 1:
                print('r =', r, 'regular', row)
            if r in (1, 3):
                alt = tuple(unrestricted(6*t+r, n, True) for n in (1, 2, 4))
                assert alt == (6, 0, 6), (t, r, alt)
                if t == 1:
                    print('alternating central absolute sum', alt)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for these checks")

    check_rows()
    minimums()
