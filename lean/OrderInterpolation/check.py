"""Independent exact tests for finite simultaneous integral interpolation."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import permutations
from math import gcd


# Dense coefficients in increasing order. Zero has the empty list.
def trim(P):
    while P and not P[-1]:
        P.pop()
    return P


def add(P, Q, c=1):
    R = list(P) + [0] * max(0, len(Q)-len(P))
    for i, b in enumerate(Q):
        R[i] += c*b
    return trim(R)


def mul(P, Q):
    R = [0] * (len(P)+len(Q))
    for i, a in enumerate(P):
        if a:
            for j, b in enumerate(Q):
                if b:
                    R[i+j] += a*b
    return trim(R)


def divide(P, Q):
    assert Q and Q[-1]
    R = trim(list(P))
    V = [0] * max(0, len(R)-len(Q)+1)
    while len(R) >= len(Q):
        i = len(R)-len(Q)
        u = R[-1] if Q[-1] == 1 else F(R[-1], Q[-1])
        V[i] = u
        for j, b in enumerate(Q):
            R[i+j] -= u*b
        trim(R)
    return trim(V), R


def integers(P):
    assert all(x.denominator == 1 for x in P)
    return [int(x) for x in P]


def inverse(P, Q):
    a, b = Q, divide(P, Q)[1]
    u, v = [], [1]
    while b:
        q, r = divide(a, b)
        a, b = b, r
        u, v = v, add(u, mul(q, v), -1)
    assert len(a) == 1
    w = [F(x, a[0]) for x in u]
    assert divide(mul(P, w), Q)[1] == [1]
    return w


@lru_cache(None)
def phi(d):
    assert d > 0
    Q = [-1] + [0]*(d-1) + [1]
    for e in range(1, d):
        if d % e == 0:
            Q, R = divide(Q, phi(e))
            assert not R
    assert len(Q)-1 == sum(gcd(i, d) == 1 for i in range(1, d+1))
    return integers(Q)


def vp(n, p):
    assert n > 0 and p >= 2
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def plan(n, a, E):
    T = 2 ** vp(n, 2)
    m = n//T
    used = {h:int(h == 1) for h in range(1, m+1) if m % h == 0}
    Q = [1]
    for d, e in sorted(a.items()):
        u = 2 ** vp(d, 2)
        assert e >= 0 and d//u in used
        used[d//u] += e*max(1, u//2)
        for _ in range(e):
            Q = mul(Q, phi(d))
    assert max(used.values()) <= T
    assert len(E) == len(set(E))
    goals = {}
    for p in E:
        assert p > 2 and all(p % j for j in range(2, p))
        v = vp(n, p)
        q = p ** (v+1)
        b = sum((len(phi(p**j))-1)*a.get(p**j,0) for j in range(v+1))
        t = len(phi(q))-1
        e = (b+t-1)//t
        assert t*(e-1) < b <= t*e
        assert 0 < n % q < q
        goals[q] = p, [p**e] * (n % q)
    return Q, goals


def verify(H, n, a, Q, goals):
    assert not divide(H, Q)[1]
    assert all(y % 2 == 0 for y in add(H, [1]*n, -1))
    for d, e in a.items():
        for j in range(e):
            P = [x*i**j for i,x in enumerate(H)]
            assert not divide(P, phi(d))[1]
    for q, (_, Y) in goals.items():
        assert not divide(add(H, Y, -1), phi(q))[1]


def solve(n, a, E):
    Q, goals = plan(n, a, E)
    V, R = divide([1]*n, Q)
    assert all(x % 2 == 0 for x in R)
    H = mul(Q, [x % 2 for x in V])
    B = list(Q)
    # Solve one integral correction at a time by inversion over Q[X].
    for q, (_, Y) in goals.items():
        A = mul([2], B)
        U = inverse(A, phi(q))
        G = integers(divide(mul(U, add(Y, H, -1)), phi(q))[1])
        H = add(H, mul(A, G))
        B = mul(B, phi(q))
    verify(H, n, a, Q, goals)
    # Force high coefficients beyond n even in small examples.
    H = add(H, mul([0]*(n+len(H)+1) + [2], B))
    verify(H, n, a, Q, goals)
    k = a.get(1, 0)
    w = divide(H, B)[1]
    early = len(w) <= n
    gr = []
    for i in range(len(H)):
        # Integral Ramanujan sums at prime powers are in the column span.
        g = sum(q*int(i % q == 0)-(q//p)*int(i % (q//p) == 0)
                for q,(p,_) in goals.items())
        gr.append(g + (i**(k-1) if k else 0))
    u = [g + sum(F((i+1)**s, s+2) for s in range(k))
         for i,g in enumerate(gr)]
    phase = sum(x*g for x,g in zip(H, gr))
    assert phase == sum(x*t for x,t in zip(H, u))
    assert (phase-sum(gr[:n])) % 2 == 0
    if early:
        assert phase == sum(x*t for x,t in zip(w, u))
    return int(early), int(phase != sum(x*g for x,g in zip(H[:n], gr)))


def negative():
    # Allowing p=2 with n=2 and Q=X-1 would require H=J mod 2
    # and H=2J mod Phi_4. Their reductions disagree modulo Phi_4.
    assert divide([1, 1], phi(4))[1] == [1, 1]
    # Overdraw the order-one budget at n=4 by one.
    Q = [1]
    for _ in range(4):
        Q = mul(Q, phi(1))
    assert any(x % 2 for x in divide([1]*4, Q)[1])


def main():
    samples = [
        (1, {}, ()),
        (1, {}, (3,5)),
        (2, {1:1}, (3,)),
        (4, {1:1,4:1}, (3,5)),
        (8, {1:7}, (3,5,7)),
        (8, {1:0,2:1,4:1,8:1}, (3,5)),
        (9, {3:1,9:1}, (3,7)),
        (12, {1:2,2:1,3:2,6:2}, (3,5,7)),
        (16, {1:15}, (3,5,7)),
        (24, {1:3,2:1,3:4,6:1}, (3,5,7)),
        (36, {1:2,3:2,9:1}, (3,5)),
        (60, {1:3,3:1,5:1,15:1}, (3,5,7)),
        (96, {1:5,3:2,6:3,12:1}, (3,5,7)),
        (128, {1:4,2:2,4:1,8:2}, (3,5)),
    ]
    total = fits = tail = 0
    for n, a, E in samples:
        for order in permutations(E):
            b, t = solve(n, a, order)
            total += 1
            fits += b
            tail += t
    assert 0 < fits < total and 0 < tail < total
    negative()
    print("Profiles and ordered simultaneous lifts", len(samples), total)
    print("Bias pairings with a representative fitting the interval", fits)
    print("Full integer pairings changed by truncation to the prefix", tail)
    print("Even external prime and overdrawn internal budget obstructions verified")
    print("All checks passed.")


if __name__ == "__main__":
    main()
