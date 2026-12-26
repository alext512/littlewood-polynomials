"""Part D. Integral increments, modulated boxes and the central cut."""

from math import comb
from pathlib import Path
from runpy import run_path

here = Path(__file__).parent
arithmetic = run_path(str(here / "prices.py"))
phi, adjacent, bases = (arithmetic[k] for k in ("phi", "adjacent", "bases"))
poly = run_path(str(here / "roots.py"))
mul, mono, cyclo, rem = (poly[k] for k in ("mul", "mono", "cyclo", "rem"))


def taylor(a, j):
    return [comb(i, j) * a[i] for i in range(j, len(a))]


def determinant(rows):
    a = [row[:] for row in rows]
    d = len(a)
    sign = den = 1
    for j in range(d):
        i = next((i for i in range(j, d) if a[i][j]), None)
        if i is None:
            return 0
        if i != j:
            sign *= -1
            a[i], a[j] = a[j], a[i]
        for i in range(j+1, d):
            for h in range(j+1, d):
                num = a[i][h]*a[j][j] - a[i][j]*a[j][h]
                a[i][h], r = divmod(num, den)
                assert r == 0
        den = a[j][j]
    return sign*den


def factor(s, m):
    result = 1
    u = phi(s)
    for t, count in m.items():
        p = adjacent(s, t)
        if p:
            result *= p**((count*min(u, phi(t)) + u-1)//u)
    return result


def steps():
    cases = coords = nonunit = 0
    for a in range(1, 7):
        initial = {s: (a+s*s) % 4 for s in range(1, 17)}
        m = initial.copy()
        plan, product = [], [1]
        for s in m:
            for _ in range(m[s]):
                product = mul(product, cyclo(s))
            for i in range(1, 2 + (a*s) % 3):
                plan.append((i*phi(s), s, i))
        for _, s, i in sorted(plan):
            j = m[s]
            g = rem(taylor(product, j), cyclo(s))
            size = phi(s)
            matrix = [rem([0]*u + g, cyclo(s)) for u in range(size)]
            det = determinant(matrix)
            assert det
            c = s**j * factor(s, m)
            nonunit += int(c > 1)
            for u in range(size):
                trial = matrix[:]
                trial[u] = [c] + [0]*(size-1)
                assert determinant(trial) % det == 0
                coords += 1
            assert factor(s, m) <= factor(s, initial) * 16**(5*i+1)
            m[s] += 1
            product = mul(product, cyclo(s))
            cases += 1
    print("integral steps", cases, "nonunit", nonunit, "Cramer coordinates", coords)


def mobius(m):
    primes = bases(m)
    return 0 if any(m % (p*p) == 0 for p in primes) else (-1)**len(primes)


def trace(s, u):
    return sum(j*mobius(s//j) for j in range(1, s+1) if s % j == u % j == 0)


def boxes():
    grid = {1: 4, 2: 3, 3: 4, 4: 2, 5: 1, 6: 3, 9: 1}
    tests = fixed = 0
    for s, g in grid.items():
        for j in range(g):
            R, Z = 29, 37
            c = R * Z**j
            T = [1]*R
            for t, h in grid.items():
                for _ in range(h):
                    T = mul(T, [1]*(t*s))
                    c *= t*s
            for _ in range(j):
                T = mul(T, [-1] + mono(Z-1))
            n = len(T) + 7
            for u in range(phi(s)):
                a = [v*trace(s, u+j-i) for i, v in enumerate(T)] + [0]*7
                for rev in (False, True):
                    for t, h in grid.items():
                        for l in range(j+1 if s == t else h):
                            b = rem(taylor(a[::-1] if rev else a, l), cyclo(t))
                            if t == s and l == j:
                                exp = n-1-2*j-u if rev else u
                                v = -c if rev and j % 2 else c
                                assert b == rem([0]*exp + [v], cyclo(s))
                                fixed += 1
                            else:
                                assert not any(b)
                            tests += 1
    print("Taylor and reversal tests", tests, "nonzero target rows", fixed)


def centers():
    # Clear all denominators by 19.
    scale = 19
    G = mul(mul(cyclo(1), cyclo(1)), cyclo(2))
    total = nonzero = 0
    for sigma in (-1, 1):
        for m in range(5, 23):
            for t in range(-8, 9):
                n = 2*m
                base = [scale]*m + [0]*m
                w = mul([0]*(m-2) + [t], G)
                w += [0]*(n-len(w))
                W = [base[i] + w[i] + sigma*(base[-i-1]+w[-i-1]) for i in range(n)]
                A = W[:m] + [0]*m
                v = rem([x-y for x, y in zip(A, base)], G)
                # Pull back by X^(m-3) in the power basis.
                assert G[0] == 1
                for _ in range(m-3):
                    v = [x - y*v[0] for x, y in zip(v[1:]+[0], G[1:])]
                c = [0]*n
                for i, x in enumerate(v):
                    c[m-3+i] = scale*((x + 2*scale)//(4*scale))
                H = [x + 2*(c[i] - sigma*c[-i-1]) for i, x in enumerate(base)]
                assert all(x % (2*scale) == base[i] for i, x in enumerate(H))
                assert not any(rem([x + sigma*H[-i-1] - W[i] for i, x in enumerate(H)], G))
                nonzero += int(any(rem([x-y for x, y in zip(H, A)], G)))
                total += 1
    print("center cuts", total, "nonzero final errors", nonzero)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    steps()
    boxes()
    centers()
