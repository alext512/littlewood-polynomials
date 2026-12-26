"""Integer checks for the adjustments and folds in A and the missing row in B."""

from functools import lru_cache, reduce
from math import gcd, lcm

# Coefficients in ascending order. Remainders are padded to the full degree.


def mono(i):
    return [0]*i + [1]


def add(a, b):
    c = [0]*max(len(a), len(b))
    for poly in (a, b):
        for i, x in enumerate(poly):
            c[i] += x
    return c


def mul(a, b):
    w = [0]*(len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            w[i+j] += x*y
    return w


def product(*polys):
    return reduce(mul, polys, [1])


def power(a, k):
    return product(*([a]*k))


def divide(a, b):
    assert b[-1] == 1
    a = list(a)
    d = len(b) - 1
    q = [0]*max(0, len(a)-d)
    while len(a) > d:
        x = a.pop()
        offset = len(a) - d
        q[offset] = x
        for i in range(d):
            a[offset+i] -= x*b[i]
    return q, a + [0]*(d-len(a))


def rem(a, b):
    return divide(a, b)[1]


def folded():
    pairs = 0
    Y = [-1, 1]
    n = 120
    for k in range(1, 9):
        R, Z = n//4, n//(4*k)
        F = product(power(Y, k), [1, 2, 1], [1]*3, [1, -1, 1])
        d = len(F) - 1
        H = F + [0]*(n - len(F))
        T = [2*(x + (-1)**k*y) for x, y in zip(H, H[::-1])]
        assert not any(rem(T, F))
        assert rem(T, power(Y, k+1))[k] == 4*12
        W = product(power(add(mono(Z), [-1]), k), [1]*R, [1, 2, 1], [1]*3, [1]*6)
        assert len(W) <= n and not any(rem(W, F))
        assert rem(W, power(Y, k+1))[k] == Z**k * R * 72
        assert max(map(abs, W)) <= 2**k * 72
        cols = [rem(mono(i), F) for i in range(n)]
        for sign in (-1, 1):
            for j in range(d):
                seq = [x[j] + sign*y[j] for x, y in zip(cols, cols[::-1])]
                for i in range(n//2-d):
                    assert sum(a*seq[i+t] for t, a in enumerate(F)) == 0
                t = [(j*i+1) % 7 - 3 for i in range(n)]
                z = [x + sign*y for x, y in zip(t, t[::-1])]
                w = rem(z, F)[j]
                assert sum(x*y for x, y in zip(z, seq)) == 2*w
                assert sum(z[i]*seq[i] for i in range(n//2)) == w
                pairs += 1
    print("adjustments", 8, "folded pairings", pairs)


@lru_cache(None)
def cyclo(n):
    a = add(mono(n), [-1])
    for d in range(1, n):
        if n % d == 0:
            a, r = divide(a, cyclo(d))
            assert not any(r)
    assert len(a) - 1 == sum(gcd(i, n) == 1 for i in range(n))
    return a


def norm(poly, n):
    """Determinant of multiplication using fraction-free elimination."""
    b = cyclo(n)
    d = len(b)-1
    a = [rem([0]*i + poly, b) for i in range(d)]
    sign = den = 1
    for j in range(d):
        pivot = next((i for i in range(j, d) if a[i][j]), None)
        if pivot is None:
            return 0
        if pivot != j:
            a[j], a[pivot] = a[pivot], a[j]
            sign *= -1
        for i in range(j + 1, d):
            for t in range(j + 1, d):
                num = a[j][j]*a[i][t] - a[i][j]*a[j][t]
                a[i][t], mod = divmod(num, den)
                assert mod == 0
        den = a[j][j]
    return sign*den


def base(n):
    return next(i for i in range(2, n+1) if n % i == 0)


def digits():
    sites = projections = changes = 0
    for P, Q, Z in [(2, 3, 16), (4, 3, 32), (8, 9, 32), (3, 5, 16),
                    (9, 5, 8), (5, 9, 16), (7, 5, 8)]:
        p, q = base(P), base(Q)
        s, v = P*Q, P if p == 2 else p
        t = Z if p == 2 else P*Z
        n = lcm(s, t)
        f, labels = [], {}
        for i in range(n):
            x = i*p // P % p
            free = i % P == 0 if p == 2 else x == 0
            sign = 1 if p == 2 or 2*x < p else -1
            f.append(0 if free else sign * (-1)**(2*i//Z))
            if free:
                assert labels.setdefault(i % (s//v), i % s) == i % s
                sites += 1
        assert len(labels) == s//v and v*f.count(0) == n
        for u in ([t//2, s] if p == 2 else [t//2, t//p, s]):
            assert all(sum(f[i::u]) == 0 for i in range(u))
            projections += 1
        F, G = cyclo(P), cyclo(Q)
        assert norm(G, s) == p**(len(G)-1)
        assert norm(F, s) == q**(len(F)-1)
        A = product(power([-1, 1], 3), power(G, 3), power(F, 2))
        N = norm(A, s)
        assert N == p**(3*(len(G)-1)) * q**(2*(len(F)-1))
        for e in range(4):
            bracket = add(mono(e), mul(G, [2, -3, 1]))
            b = norm(bracket, s)
            assert b % p
            change = product([2], A, bracket)
            assert not any(rem(change, A))
            assert any(rem(change, mul(A, G)))
            assert norm(change, s) == 2**(len(cyclo(s))-1)*N*b
            changes += 1
        print("P", P, "Q", Q, "period", t, "free labels", len(labels), "norm", N)
    print("free sites", sites, "zero projections", projections, "changed values", changes)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    folded()
    digits()
