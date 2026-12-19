"""Additional exact checks on the signed lift, §§12–17.

Python 3.11, stdlib only. Reuse integer polynomial and exact rational
linear algebra utilities in the companion paper on maximum order.
"""
from pathlib import Path
from math import comb
import runpy

helpers = runpy.run_path(str(Path(__file__).resolve().parents[1] /
                              'order' / 'check.py'))
add, mul, div, parity, pad, solve, phi = [helpers[s] for s in
    ('add', 'mul', 'div', 'parity', 'pad', 'mat_inverse_solve', 'phi')]


def lift(n, k):
    # p=3 gives h=2, J=3, a_p=1, E={3,5,7}.
    assert (n & -n) >= k+10 and n % 3
    sign = (-1)**k
    s = (k-1)//2
    z = [0, 0, 0]
    odd = [i for i in range(3) if len(range(i, n, 3)) % 2]
    assert len(odd) == 2
    z[odd[0]], z[odd[1]] = 1, sign
    z[3-sum(odd)] = -sum(z)
    S = [v * 3**s for v in z]
    Q = [1]
    for _ in range(k-3):
        Q = mul(Q, [-1, 1])
    for _ in range(3):
        Q = mul(Q, [-1, 0, 0, 0, 1])
    L = n - len(Q)
    U = [1]*n
    W, rem = div(U, Q)
    assert not parity(rem)
    W = parity(W)
    assert len(W) == L+1 and W == W[::-1]
    F = mul(Q, W)
    assert all(v % 2 for v in F)
    # Each target is a pair (numerator,denominator).
    targets = {3: (S, [1])}
    plus = [1, 1]
    for d in (5, 7):
        a = d**((k + d - 2)//(d-1))
        v = [a]*(n % d)
        targets[d] = ((mul(v, [1, -1]), plus) if sign == -1 else (v, [1]))

    def res(t, d):
        return pad(div(t, phi(d))[1], d-1)

    m = sum(d-1 for d in targets)
    cols = []
    rhs = [a for d, (v, den) in targets.items()
           for a in res(add(v, mul(F, den), -1), d)]
    for i in range(m):
        q = [0]*i + [2*x for x in mul(plus, Q)]
        cols.append([a for d, (_, den) in targets.items()
                     for a in res(mul(q, den), d)])
    half = pad(solve(list(zip(*cols)), rhs), L+1)
    G = add(half, half[::-1])
    H = add(F, mul(Q, G), 2)
    assert len(H) == n and parity(H) == U and not div(H, Q)[1]
    assert all(a == sign*b for a, b in zip(H, H[::-1]))
    for d, (v, den) in targets.items():
        assert not any(res(add(mul(den, H), v, -1), d))
    assert [sum(H[i::3]) for i in range(3)] == S
    return H, sign, S


def half_phase(H, k, sign, S):
    # Use integer numerators throughout. Start with a cyclic Ramanujan sum
    # supported positively on the first class of odd size. Subtract the
    # interpolated ordinary polynomial to get integral errors. Finally
    # impose reflection by summing or subtracting the reversed sequences.
    n = len(H)
    scale = 3**(k//2)
    i = next(i for i in range(3) if len(range(i, n, 3)) % 2)
    U = [3*(j % 3 == i)-1 for j in range(n)]
    row, coeff = U[:k], []
    while row:
        coeff.append(row[0])
        row = [y-x for x, y in zip(row, row[1:])]
    P = [sum(comb(j, t)*x for t, x in enumerate(coeff)) for j in range(n)]
    assert all((u-p) % scale == 0 for u, p in zip(U, P))

    def reflect(x):
        return [v+sign*w for v, w in zip(x, x[::-1])]

    u, p = reflect(U), reflect(P)
    assert 2*max(map(abs, u)) < scale
    g = [(x-y)//scale for x, y in zip(u, p)]
    # The normalized estimate of w is not used. From the prescribed
    # pairings at 3 and 1 we have the exact value of the full sum.
    whole = sum(S[i]*u[i] for i in range(3))
    assert whole == sum(a*b for a, b in zip(H, u))
    first = sum(x*y for x, y in zip(H[:n//2], g))
    assert whole == 2*first*scale
    assert (first-sum(g[:n//2])) % 2 == 0 and first % 2 == 1
    return first


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for these checks")

    count = 0
    values = set()
    for k in range(5, 13):
        for n in (128, 256, 384, 512, 640, 768, 896, 1024, 2048, 4096):
            if n % 3 == 0:
                continue
            H, sign, S = lift(n, k)
            values.add((sign, half_phase(H, k, sign, S)))
            count += 1
    print('signed lifts checked', count)
    print('reflection and integer pairing on first half', sorted(values))
