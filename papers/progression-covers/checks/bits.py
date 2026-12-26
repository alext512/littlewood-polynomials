"""Short-grid and gap checks, CPython 3.11. All arithmetic here is exact."""
from fractions import Fraction as F
from math import isqrt


def solve(a, b):
    m = [r[:] + [x] for r, x in zip(a, b)]
    for i, row in enumerate(m):
        assert row[i]
        m[i] = [F(x, row[i]) for x in row]
        for j in range(len(m)):
            if j != i:
                m[j] = [x - m[j][i]*y for x, y in zip(m[j], m[i])]
    return [r[-1] for r in m]


def mod2(u):
    # PV=(X+1)^3 (X+1) (X^2+X+1) (X^2+1).
    v = 1
    for b in (3, 3, 3, 3, 7, 5):
        v = (v ^ (v << 1)) if b == 3 else (v ^ (v << 2) ^ ((v << 1) if b == 7 else 0))
    assert v.bit_length() == 9
    while u.bit_length() >= v.bit_length():
        u ^= v << (u.bit_length()-v.bit_length())
    return u


def features(t, r):
    # t twice the unscaled position
    s = (-1)**r
    return (1, t, s, s*t, (1,0,-1)[r%3], (0,1,-1)[r%3],
            (1,0,-1,0)[r%4], (0,1,0,-1)[r%4])


def pairing(x, col):
    return [sum(a*b for a, b in zip(x, u)) for u in zip(*col)]


def instance(n, h):
    J = 12
    W = 48
    assert h % W == 0 and n%4 == 0
    N = n+2*h
    assert mod2((1 << h)-1) == 0
    assert mod2((1 << N)-1 ^ (((1 << n)-1) << h)) == 0
    signs = [1,-1,-1,1]*(n//4)
    goal = pairing(signs, [features(2*(j+h), j+h) for j in range(n)])
    assert goal[0:3] == [0]*3 and goal[3] != 0
    y = n+J
    f = [[0]*y for _ in range(J)]
    for j, a in enumerate(signs):
        assert not any(f[j%J][j:j+J])
        f[j%J][j:j+J] = [a]*J

    def verify(g):
        # Integrate the linear rows over whole cells at the new scale.
        s = [0]*8
        for r, row in enumerate(g):
            p = pairing(row, [features(2*i+1, r) for i in range(len(row))])
            s = [a+b for a,b in zip(s, p)]
        assert s == [J*x for x in goal]

    verify(f)
    verify([[0]*h + row + [0]*h for row in f])
    # Obtain slack in this example by averaging disjoint translates instead.
    a = N//y
    assert a >= 3
    g = [[F(x,a) for x in row]*a+[0]*(N-a*y) for row in f]
    verify(g)
    w = [F(0)]*N
    for r in range(J):
        count = len(range(r, N, J))
        for i in range(N):
            # Unit cell subdivided into count units, receiver intervals size N.
            lo, hi = i*count, (i+1)*count
            for b in range(lo//N, (hi-1)//N+1):
                overlap = min((b+1)*N,hi) - max(b*N,lo)
                w[r+b*J] += F(overlap,N)*g[r][i]
    col = [features(2*j, j) for j in range(N)]
    err = [a-b for a,b in zip(goal,pairing(w,col))]
    assert any(err)
    gram = [[sum(a*b for a,b in zip(u,v)) for u in zip(*col)] for v in zip(*col)]
    correction = solve(gram, err)
    fixed = [u + sum(a*b for a,b in zip(c,correction)) for u,c in zip(w,col)]
    paired = [(x+y)/2 for x,y in zip(fixed, reversed(fixed))]
    for word in fixed, paired:
        assert pairing(word, col) == goal and max(map(abs,word)) < F(1,2)
    return sum(bool(x) for x in err)


def ranges():
    hit = [0,0,0]
    for b in range(24,181,4):
        P = 2**b
        for e in range(3*b//2, 4*b+5):
            k = 2**e
            s = next(s for s in (2,3,4) if P**(2*s-1) <= k*k <= 256*P**(2*s+1))
            hit[s-2] += 1
            # rho bounds with the prefactors h, d and shifts removed.
            assert P**(2*s+2) <= k*k*P**3 and k*k*P <= 256*P**(2*s+2)
    return hit


if __name__ == "__main__":
    print("nonzero errors before exact correction")
    for n in (64, 100, 104, 120):
        print(n, [instance(n, h) for h in (144, 192, 336)])
    print("s=2,3,4", ranges())
