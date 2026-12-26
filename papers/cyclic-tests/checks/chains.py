"""Part B. Integral lifting on full prime-power chains and the averaging filter."""
from functools import reduce


def mul(a, b):
    c = [0] * (len(a) + len(b) - 1)
    if len(a) > len(b):
        a, b = b, a
    for i, v in enumerate(a):
        if v:
            for j, t in enumerate(b):
                c[i + j] += v * t
    return c


def product(seq):
    return reduce(mul, seq, [1])


def fold(a, q):
    out = [0] * q
    for i, v in enumerate(a):
        out[i % q] += v
    return out


def same(a, b, q):
    return len({x - y for x, y in zip(fold(a, q), fold(b, q))}) == 1


def binary_quotient(n, p):
    z = [1] * n
    a = [0] * (n + 1 - len(p))
    for i in reversed(range(len(a))):
        a[i] = z[i + len(p) - 1]
        if a[i]:
            for j, v in enumerate(p):
                z[i + j] ^= v % 2
    assert not any(z)
    return a


def invert(a, periods, q):
    """Modulo U_q the inverse of U_d is U_l(X^d) for ld congruent to 1 mod q."""
    a = fold(a, q)
    for d in periods:
        length = pow(d, -1, q)
        b = [0] * q
        for i in range(length):
            b[(i * d) % q] += 1
        a = fold(mul(a, b), q)
    return a


def place(r, q, grade, paired):
    b = [0] * (grade + 1)
    if not paired:
        b[:q] = r
        return b
    adjust = []
    for i in range(q):
        j = (grade - i) % q
        assert r[i] == r[j]
        if i == j and (grade % 2 or (grade // 2) % q != i):
            adjust.append(i)
    assert len(adjust) <= 1
    shift = r[adjust[0]] % 2 if adjust else 0
    for i in range(q):
        j = (grade - i) % q
        if j < i:
            continue
        x = r[i] + shift
        if i == j:
            if x % 2:
                assert grade % 2 == 0 and grade // 2 % q == i
                b[grade // 2] += 1
                x -= 1
            x //= 2
        b[i] += x
        b[grade - i] += x
    assert same(b, r, q)
    return b


def extend(n, k, paired):
    p = product([[-1, 1]] * k + [[1] * t for t in (2, 2, 3, 3, 5, 7)])
    w = binary_quotient(n, p)
    assert w == w[::-1]
    ell = len(w) - 1
    periods = (8, 9, 25, 7)
    active = (8, 9, 25) if n == 1680 else (9, 25)
    dropped = (7,) if 8 in active else (7, 2, 2)
    d = product([1] * q for q in dropped)
    g = mul(d, w)
    for i in (1, 3, 6, 9, 13):
        g[i] += 2 * i
        if paired:
            g[-1 - i] += 2 * i
    result = w[:]
    fixed = 0
    for q in periods:
        gq = invert(g, dropped, q) if q in active else [0] * q
        diff = [v - z for v, z in zip(gq, fold(w, q))]
        e = diff[0] % 2
        assert all(z % 2 == e for z in diff)
        others = [t for t in periods if t != q]
        m = product([1] * t for t in others)
        r = invert([(z - e) // 2 for z in diff], others, q)
        grade = ell + 1 - len(m)
        lift = mul(m, place(r, q, grade, paired))
        assert len(lift) == len(w)
        result = [v + 2 * z for v, z in zip(result, lift)]
        fixed += int(paired and q == 8 and grade % 2 == 0)
    h = mul(result, p)
    assert len(h) == n and all(v % 2 for v in h)
    if paired:
        assert h[::-1] == [(-1) ** k * v for v in h]
    for q in periods:
        if q in active:
            assert same(mul(result, d), g, q)
        else:
            assert same(result, [0], q)
    return len(periods), fixed


def quotient(a, b):
    a = a[:]
    assert b[-1] == 1
    n = len(b) - 1
    q = [0] * (len(a) - n)
    for i in reversed(range(len(q))):
        q[i] = a[i + n]
        for j, x in enumerate(b):
            a[i + j] -= q[i] * x
    assert not any(a)
    return q


def averaging():
    tests = 0
    for period in (15, 25, 45, 75):
        for s in (2, 4, 8, 7, 11):
            f = [0] * (period * (s - 1) + 1)
            f[::period] = [1] * s
            phi = [1] * s if s not in (4, 8) else [1] + [0] * (s // 2 - 1) + [1]
            for j in (1, 2, 3):
                h = product([f] * j)
                assert fold(h, period) == [s ** j] + [0] * (period - 1)
                for _ in range(j):
                    h = quotient(h, phi)
                tests += 1
    assert not same([1, 0, 0, 1, 0, 0, 1], [0], 3)
    print("averaging tests", tests, "noncoprime control R=s=3 fails as required")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    counts = [extend(n, k, paired) for n in (1680, 3360, 6720)
              for k in range(10, 14) for paired in (True, False)]
    print("integral extensions", len(counts), "chain checks", sum(x for x, _ in counts),
          "two fixed classes", sum(y for _, y in counts))
    averaging()
