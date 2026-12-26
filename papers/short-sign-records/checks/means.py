"""Check the unreduced digit positions and the sums on subprogressions.

The 2h coordinates are sums and first moments for each residue modulo h.
The second example computes exact marginal updates on three small factors.
"""

from math import prod


def add_shift(out, v, j, h, weight=1):
    for i in range(h):
        r = (i + j) % h
        out[r] += weight * v[i]
        out[r + h] += weight * (v[i + h] + j * v[i])


def basis(j, h):
    v = [0] * (2 * h)
    v[j % h] = 1
    v[h + j % h] = j
    return v


def convolution(a, b):
    v = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            v[i + j] += x * y
    return v


def score(q, y):
    return (y * y + 5 * y + 7 * q) % 13 - 5


def checks():
    placements = access = skew = width = full = 0
    for q in ([], [3], [4, 3], [4, 3, 5], [2, 3, 5, 7], [8, 9, 5]):
        R = prod(q)
        A = convolution([1] * 9, convolution([1] * 11, [1] * 11))
        for left in (0, 19, 1367):
            n = left + R * (len(q) + len(A))
            v = [0] * n
            reduced = [0] * n
            for i in range(R):
                a = left
                r = i
                for p in q:
                    a += (r % p) * (R // p)
                    r //= p
                s = -3 + sum(score(p, a % p) for p in q)
                for k, u in enumerate(A):
                    sign = 1 if s < 0 else -1
                    v[a + k * R] += sign * u
                    reduced[left + (a - left) % R + k * R] += sign * u
            assert max(map(abs, v)) <= 121
            skew += v != reduced
            totals = [sum(v[j::11]) for j in range(11)]
            linear = [sum(i * v[i] for i in range(j, n, 11)) for j in range(11)]
            assert len(set(totals)) == len(set(linear)) == 1
            placements += 1
            for mask in range(2 ** len(q)):
                P = prod(p for j, p in enumerate(q) if (mask >> j) & 1)
                h = (1, 4, 6, 9, 10)[(mask + left) % 5]
                for e in range(P):
                    fixed = left
                    t = -3
                    for p in q:
                        if P % p == 0:
                            u = ((e - left) * pow(R // p, -1, p)) % p
                            fixed += u * (R // p)
                            t += score(p, e % p)
                    assert fixed >= e and (fixed - e) % P == 0
                    dp = {t: basis((fixed - e) // P, h)}
                    for p in q:
                        if P % p:
                            nxt = {}
                            for s, b in dp.items():
                                for y in range(p):
                                    j = s + score(p, (left + y * (R // p)) % p)
                                    add_shift(
                                        nxt.setdefault(j, [0] * (2 * h)), b, y * (R // p // P), h
                                    )
                            dp = nxt
                            width = max(width, len(dp))
                    b = [0] * (2 * h)
                    for s, u in dp.items():
                        add_shift(b, u, 0, h, 1 if s < 0 else -1)
                    w = [0] * (2 * h)
                    for j, weight in enumerate(A):
                        add_shift(w, b, j * R // P, h, weight)
                    direct = [0] * (2 * h)
                    for j, i in enumerate(range(e, n, P)):
                        direct[j % h] += v[i]
                        direct[j % h + h] += j * v[i]
                    assert w == direct
                    access += 1
                    full += P == R
    print(
        "placements",
        placements,
        "changed by reducing position",
        skew,
        "queries",
        access,
        "full strides",
        full,
        "max score states",
        width,
    )


def updates():
    R = 3 * 4 * 5
    cols = [[0, 1 + i % 3, 4 + i % 4, 8 + i % 5] for i in range(R)]

    def sums(values):
        w = [0] * 13
        for c, x in zip(cols, values):
            for j in c:
                w[j] += x
        return w

    goal = sums([(i * i + 3 * i) % 9 - 4 for i in range(R)])
    y = [0] * 13
    for step in range(257):
        b = [4 * x - step * g for x, g in zip(y, goal)]
        a = [1 if sum(b[j] for j in c) < 0 else -1 for c in cols]
        bound = sum(v * v for v in b)
        assert bound <= 4 * 13 * 16 * step * R * R
        y = [x + u for x, u in zip(y, sums(a))]
    print("marginal updates checked", 256, "final squared error", bound, "/", (4 * 256 * R) ** 2)


if __name__ == "__main__":
    checks()
    updates()
