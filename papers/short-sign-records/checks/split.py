"""Compare digit descent against explicit assembly for a three-dimensional remainder.

Here F=(1-X)^2(1+X). The coordinates are the even and odd sums and
the sum weighted by the integer part of the half-index. Means are in fifths.
"""

ZERO = (0, 0, 0)


def add(a, b):
    return tuple(x + y for x, y in zip(a, b))


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b))


def scale(a, c):
    return tuple(c * x for x in a)


def col(i):
    return (1 - i % 2, i % 2, i // 2)


def lift(a, start, q):
    return add(
        add(scale(col(start), a[0]), scale(col(start + q), a[1])),
        scale(sub(col(start + 2 * q), col(start)), a[2]),
    )


def image(w):
    return (sum(w[::2]), sum(w[1::2]), sum(i // 2 * v for i, v in enumerate(w)))


def nearest(w):
    start = len(w) - 3
    center = image([1] * len(w))
    b = lift(sub(image(w), scale(center, 5)), -start, 1)
    target = center
    for i, x in enumerate((b[0] - b[2], b[1], b[2])):
        step = (x + 5) // 10
        assert abs(x - 10 * step) <= 5
        target = add(target, scale(col(start + i), 2 * step))
    return target


def solve(m, a):
    # Choose the counts by parity, then move the largest half-indices first.
    sizes = ((m + 1) // 2, m // 2)
    counts = []
    for i, n in enumerate(sizes):
        c, rem = divmod(a[i] + n, 2)
        assert not rem and 0 <= c <= n
        counts.append(c)
    need, rem = divmod(a[2] + sum(x * (x - 1) // 2 for x in sizes), 2)
    need -= sum(x * (x - 1) // 2 for x in counts)
    assert not rem and need >= 0
    b = [-1] * m
    for i in range(2):
        for j in reversed(range(counts[i])):
            delta = min(need, sizes[i] - counts[i])
            need -= delta
            b[2 * (j + delta) + i] = 1
    assert need == 0 and image(b) == a
    return b


branches = leaves = nonzero = max_mass = 0


def build(w, t, qs, H):
    global branches, leaves, nonzero, max_mass
    if not qs:
        leaves += 1
        return solve(len(w), t)
    branches += 1
    cut = len(w) - H
    word = [None] * len(w)
    q = qs[0]
    remain = t
    error = ZERO
    mass = 0
    for i in range(q):
        piece = w[i:cut:q]
        u = nearest(piece)
        E = sub(scale(u, 5), image(piece))
        local = lift(E, 3 - len(piece), 1)
        coeffs = (local[0] - local[2], local[1], local[2])
        assert all(abs(x) <= 5 for x in coeffs)
        mass += sum(map(abs, coeffs))
        nonzero += E != ZERO
        error = add(error, lift(E, i, q))
        remain = sub(remain, lift(u, i, q))
        word[i:cut:q] = build(piece, u, qs[1:], H)
    max_mass = max(max_mass, mass)
    correction = sub(sub(scale(t, 5), image(w)), error)
    target = lift(remain, -cut, 1)
    assert sub(scale(target, 5), image(w[cut:])) == lift(correction, -cut, 1)
    word[cut:] = solve(H, target)
    assert image(word) == t
    return word


def query(w, t, qs, H, x):
    if not qs:
        return solve(len(w), t)[x]
    q = qs[0]
    cut = len(w) - H
    if x < cut:
        piece = w[x % q : cut : q]
        return query(piece, nearest(piece), qs[1:], H, x // q)
    for i in range(q):
        t = sub(t, lift(nearest(w[i:cut:q]), i, q))
    return solve(H, lift(t, -cut, 1))[x - cut]


if __name__ == "__main__":
    total = length = 0
    for H in (36, 40, 44, 48):
        for n in (324, 328, 336, 344, 360, 408):
            for digits in ([2, 3], [3, 2], [5, 2], [2, 5]):
                w = [1, -1, -1, 1] * (n // 4)
                assert image(w) == ZERO
                f = build(w, ZERO, digits, H)
                assert len(f) == n and all(abs(x) == 1 for x in f) and image(f) == ZERO
                for i in range(n):
                    assert f[i] == query(w, ZERO, digits, H, i)
                total += 1
                length += n
    print("words", total, "cold query comparisons", length, "splits", branches, "leaves", leaves)
    print("nonzero child errors", nonzero, "max child mass in fifths", max_mass)
