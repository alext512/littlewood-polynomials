"""Part B. First free coefficients, thresholds and a list of words."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import isqrt, lcm, prod


def power_rows(labels, shape, r):
    return [tuple(h**(1+2*j if shape == "odd" else j) for j in range(r))
            for h in labels]


def series(t, odd):
    # Exp of the logarithm in (5) or (6), by logarithmic differentiation.
    if odd:
        p = [0] + [v for a in t for v in (2*a, 0)]
    else:
        p = list(t)
    e = [Q(1)]
    for j in range(1, len(p)):
        e.append(-sum(p[i]*e[j-i] for i in range(1, j+1))/j)
    return e


def linear(rows, m):
    rows = [[Q(y) for y in row] for row in rows]
    pivots = []
    for c in range(m):
        j = len(pivots)
        f = next((i for i in range(j, len(rows)) if rows[i][c]), None)
        if f is None:
            continue
        rows[j], rows[f] = rows[f], rows[j]
        rows[j] = [x/rows[j][c] for x in rows[j]]
        for i in range(len(rows)):
            if i != j and rows[i][c]:
                rows[i] = [x-rows[i][c]*y for x, y in zip(rows[i], rows[j])]
        pivots.append(c)
    if any(row[-1] for row in rows[len(pivots):]):
        return None
    directions = []
    point = [Q(0)]*m
    for i, c in enumerate(pivots):
        point[c] = rows[i][-1]
    for j in range(m):
        if j in pivots:
            continue
        v = [Q(0)]*m
        v[j] = Q(1)
        for i, c in enumerate(pivots):
            v[c] = -rows[i][j]
        d = lcm(*(x.denominator for x in v))
        directions.append([int(d*x) for x in v])
    return point, directions


def system(t, m, odd):
    # Polynomials are stored with highest power first.
    if odd:
        a = m
    else:
        if abs(t[0]) > m or (m+t[0]) % 2:
            return None
        a = (m+t[0])//2
    e = series(t, odd)
    rows = []
    for j in range(1, len(e)):
        row = []
        for i in range(1, a+1):
            z = int(i == j)
            if odd and i <= j:
                z -= (-1)**i * e[j-i]
            row.append(z)
        row += [-e[j-i] if i <= j else 0 for i in range(1, m-a+1)]
        rows.append(row+[e[j]])
    res = linear(rows, m)
    if res is None:
        return None
    p, vs = res
    if len(vs) != max(0, m-len(t)+int(not odd)):
        return None

    def split(v, leading):
        return ([leading]+v[:a], [leading]+v[a:])
    return split(p, 1), [split(v, 0) for v in vs]


def val(p, x):
    s = 0
    for a in p:
        s = x*s+a
    return s


def monic(roots):
    p = [1]
    for z in roots:
        p = [c-z*b for b,c in zip([0]+p, p+[0])]
    return p


def check_pencil(system_data, labels, signs, odd, valid, stats):
    point, dirs = system_data
    p0, q0 = point
    a, c = len(p0)-1, len(q0)-1
    assert len(dirs) <= 1
    gap_constant = None
    if dirs and a+c >= 3 and (odd or a*c):
        p1, q1 = dirs[0]
        if odd:
            def diag(x):
                return Q(val(p0,x)*val(p1,-x)-val(p1,x)*val(p0,-x), 2*x)
        else:
            def diag(x):
                return val(p0,x)*val(q1,x)-val(p1,x)*val(q0,x)
        gap_constant = Q(diag(1))
        assert gap_constant and gap_constant.denominator == 1
        assert all(diag(z) == gap_constant for z in range(2, 2*(a+c)+2))
        gap_constant = int(gap_constant)
        stats[0] += 1

    def label(i):
        return signs[i]*labels[i] if odd else labels[i]

    def side(i):
        return int(not odd and signs[i] < 0)

    ans = set()
    seen = set()
    for i in range(len(labels)) if dirs else [None]:
        polys = point
        if dirs:
            j = side(i)
            f = val(dirs[0][j], label(i))
            if not f:
                continue
            lam = -Q(val(point[j], label(i)), f)
            if lam in seen:
                continue
            seen.add(lam)
            polys = tuple([x+lam*y for x,y in zip(A,B)] for A,B in zip(point, dirs[0]))
        if any(Q(c).denominator != 1 for p in polys for c in p):
            continue
        polys = tuple([int(c) for c in p] for p in polys)
        ids = tuple(j for j in range(len(labels)) if val(polys[side(j)], label(j)) == 0)
        if any(monic(label(i) for i in ids if side(i)==t) != polys[t] for t in (0,1)):
            continue
        if gap_constant is not None:
            for i,j in combinations(ids, 2):
                if not odd and side(i) == side(j):
                    continue
                gap = label(i)+label(j) if odd else label(i)-label(j)
                assert gap and gap_constant % gap == 0
                stats[1] += 1
        ans.add(ids)
    assert ans == set(valid)
    stats[2] += int(len(ans)>1)


def systems():
    for shape in ["ordinary","squares","odd"]:
        odd = shape == "odd"
        size = 9
        labels = list(range(size)) if shape == "ordinary" else [
            (2*i+1)**(1 if odd else 2) for i in range(size)]
        stats = [0,0,0]
        nr = 0
        for r in range(2, 6):
            cols = power_rows(labels, shape, r)
            for signs in [(1,)*size, tuple((-1)**i for i in range(size)),
                          tuple((-1)**(i//2) for i in range(size))]:
                for m in range(1,r+int(odd)+2):
                    by = {}
                    for ids in combinations(range(size), m):
                        t = tuple(sum(signs[i]*cols[i][j] for i in ids) for j in range(r))
                        by.setdefault(t, []).append(ids)
                    for t, valid in by.items():
                        nr += 1
                        data = system(t, m, odd)
                        assert data is not None
                        if len(data[1]) <= 1:
                            check_pencil(data, labels, signs, odd, valid, stats)
        if odd:
            assert system((0,0),2,True) is None
        else:
            assert system((0,0,0,0),4,False) is None
        print(shape, "systems", nr, "nonzero constants, gap tests, ties", *stats)


def thresholds():
    # Scale the Hamming loss by four. Use all predictions and targets.
    n = 6
    cnt = forced = worst = 0
    for u in product(range(5), repeat=n):
        sizes = sum(u)
        nested = [tuple(int(x >= j) for x in u) for j in range(1,5)]
        simple = [[tuple(int(x*(B+2) >= 4*j) for x in u)
                   for j in range(1,B+2)] for B in range(n+1)]
        for x in product((0,1), repeat=n):
            loss = sum(a if not c else 4-a for a,c in zip(u,x))
            B = loss//4
            choices = {t for t in nested if abs(4*sum(t)-sizes)<4*(2*B+1)}
            assert len(choices) <= 4*B+2
            worst = max(worst,len(choices))
            assert any(sum(a!=c for a,c in zip(x,y)) <= B for y in choices)
            if loss % 4 == 0:
                forced += 1
                assert any(sum(a!=c for a,c in zip(x,y)) <= B for y in simple[B])
            cnt += 1
    print("nested thresholds", cnt, "integral loss", forced, "max length", worst)


def actual():
    l = 4096
    M = prod((3,5,7,11,13,17))
    n = 8*l+12
    # All pairs allowed by (12) in the full interval, before directions.
    pairs = [(u,M//u,u+M//u) for u in range(1,isqrt(M)+1)
             if M % u == 0 and u < M//u and u+M//u < n]
    small = [q for q in pairs if q[2] < l]
    base = [(-1)**i for i in range(l)]
    for i in small[0]:
        base[i] *= -1
    assert sum(base)==2
    word = [a*(-1)**j.bit_count() for j in range(8) for a in base]
    word += [1 if i in (0,2,6,7,8,10) else -1 for i in range(12)]

    def moments(x):
        return tuple(sum(v*i**t for i,v in enumerate(x)) for t in range(4))

    assert moments(word) == (0,0,0,-96*l**3-198)
    word[:l] = [(-1)**i for i in range(l)]
    assert moments(word)[:3] == (-2,0,4*M)
    # A single addition at zero would miss the second moment.
    good = [q for q in pairs if tuple(word[i] for i in q)==(-1,-1,1)]
    assert set(small) <= set(good)
    assert len(set(i for q in good for i in q)) == 3*len(good)
    third = []
    for u,v,w in good:
        x = word[:]
        for i in (u,v,w):
            x[i] *= -1
        exact = moments(x)
        assert exact[:3]==(0,0,0) and exact[3]
        assert exact[3] == -96*l**3-198-6*M*(w-small[0][2])
        third.append(exact[3])
    print("actual n M", n, M, "pair counts all, prefix, short, eligible", len(pairs),
          len(small), sum(3*v < l for u,v,w in small), len(good))
    print("third moments min, max", min(third),max(third))


if __name__ == "__main__":
    systems()
    thresholds()
    actual()
