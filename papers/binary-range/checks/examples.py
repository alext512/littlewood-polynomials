"""Small exact checks for the introduction and Parts B, C, D, K, T of Paper IX."""
from itertools import product
from math import comb

if not __debug__:
    raise SystemExit("Run with assertions enabled.")


def sums(word, q):
    return tuple(sum(word[i::q]) for i in range(q))


def antiderivative(a, times):
    # Reconstruct a quotient by 1-X on the cycle, fixing the sum if needed.
    for left in reversed(range(times)):
        assert sum(a) == 0
        b = []
        z = 0
        for t in a:
            z += t
            b.append(z)
        avg = 0
        if left:
            avg, rest = divmod(sum(b), len(a))
            assert rest == 0
        a = tuple(y - avg for y in b)
    return a


def example():
    a = (1, -1) * 6
    solutions = []
    for word in product((-1, 1), repeat=12):
        if any(sum(f*i**j for i, f in enumerate(word)) for j in range(3)):
            continue
        solutions.append(word)
        assert word == tuple(-x for x in word[::-1])
    assert len(solutions) == 2
    word = max(solutions)
    assert solutions[0] == tuple(-x for x in word)
    assert [i for i in range(12) if word[i] != a[i]] == [4, 7]
    assert sum(i**3*f for i, f in enumerate(word)) == -198
    assert sum(x*y for x,y in zip(word, a)) == 8
    u, s = sums(a, 5), sums(word, 5)
    assert u == (1, -1, 0, 0, 0) and s == (1, -1, 2, 0, -2)
    assert all((x-y)%2 == 0 for x,y in zip(u,s))
    assert sum(abs(x-y) for x,y in zip(u,s)) == 4
    antiderivative(s, 3)
    print("length 12, order 3", len(solutions), "solutions, both negatively reflected")


def cutoff():
    for v in range(4, 25):
        T = 2**v
        # Work modulo 30T for the progression and exactly at T = 16.
        B = sum(2**j * pow(2, 2**(v-j)-1, 30*T) for j in range(v)) % (30*T)
        assert B % (2*T) == T
        h = next(i for i in range(15) if (B+2*T*i) % 15 == 0)
        assert h == (9,7,6,13)[v%4]
    b = sum(u * 2**(16//u-1) for u in (1,2,4,8))
    assert (b, b+32*9) == (33072,33360)
    print("B(16)",b,"candidate",b+32*9,"offset residues checked through v = 24")


def primary():
    cases = [(3,(1,2),2,[(0,1,-1)]),
             (5,(2,3),6,[(0,-2,1,-1,2)]),
             (5,(1,2,3,4),8,[(0,-3,-1,1,3),(0,-1,3,-3,1),(-4,1,1,1,1)])]
    thirds = []
    for p, odd, w, rows in cases:
        full = {tuple(sign*y for y in r) for sign in (-1,1) for r in rows}
        got = set()
        for a in product(*(range(-4+(i in odd),5,2) for i in range(p))):
            if sum(a) or sum(map(abs,a)) > 8:
                continue
            if all(sum(comb(i,j)*x for i,x in enumerate(a))%p == 0 for j in range(1,p-2)):
                got.add(a)
        assert {a for a in got if sum(map(abs,a)) <= w} == full
        if p == 5:
            thirds.extend(sum(comb(i,3)*y for i,y in enumerate(r)) for r in rows if not r[0])
    assert thirds == [7,13,1]
    print("primary rows up to negation", [len(t[-1]) for t in cases], "third sums", thirds)
    a = [0,1,-1]
    units = []
    for k in (3,7):
        g = antiderivative([x*3**((k-1)//2) for x in a], k)
        for _ in range(2-k%3):
            g = [g[i-2]-g[i-1] for i in range(3)]
        for _ in range(k%3):
            g = [g[i]-g[i-1] for i in range(3)]
        units.append(g[0]%3)
    assert units == [2,1]
    print("central coefficients at orders 3 and 7",units)


def rectangular():
    # Alternating sums of binomial polynomials by formal division by 2+z.
    k, h = 163, 24
    M = (2**k-2)//3
    assert M == 3897337699549074448543159553910088052415820114602
    b = [0]
    for j in range(1, 2*h+2):
        coeff, rem = divmod(-comb(M,j)-b[-1], 2)
        assert rem == 0
        b.append(coeff)
    # Product of binomial polynomials, by size of union.
    def entry(a,c):
        return sum(b[j]*comb(j,a)*comb(a,j-c) for j in range(max(a,c),a+c+1))
    mod = 3**8
    def val(x):
        if x == 0:
            return 8
        k = 0
        while x%3 == 0:
            k += 1
            x //= 3
        return k
    mat = [[entry(i,j)%mod for j in range(h+1)] for i in range(h+2)]
    exps = []
    while mat[0]:
        v,r,c = min((val(x),i,j) for i,row in enumerate(mat) for j,x in enumerate(row))
        assert v < 8
        exps.append(v)
        piv = mat.pop(r)
        p = 3**v
        unit = pow(piv[c]//p,-1,mod)
        for row in mat:
            mult = row[c]//p*unit
            for j in range(len(row)):
                row[j] = (row[j]-mult*piv[j])%mod
            assert row.pop(c) == 0
    assert exps == [2]*18+[3]*6+[4] and (k-3*(2*h+1)-1)//2 == 7
    print("rectangular valuations",exps)


def children():
    # Rows of the three normalized differences in Part T, before rotation.
    rows = [(0,-1,1),(1,0,-1),(-1,1,0)]
    for i in range(3):
        a,b = [k for k in range(3) if k != i]
        for offset,expected in [(0,2),(1,1)]:
            row = rows[(i+offset)%3]
            assert abs(row[a]-row[b]) == expected
    for level in range(6):
        n = 3**level
        for p in range(1,n+1):
            z = 2*p-n
            for t in range(-2,3):
                y = 3*t+n
                values = [t+n-p,t,t+p]
                inv = 8*n*y-3*z**2+n**2
                assert sum(values) == y
                for i,u in enumerate(values):
                    assert 24*n*u-3*(z+2*(i-1)*n)**2+(3*n)**2 == inv
    print("child determinants 2 and 1, invariant through parent width",n)


if __name__ == "__main__":
    example()
    cutoff()
    primary()
    rectangular()
    children()
