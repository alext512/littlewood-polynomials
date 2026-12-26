"""Row divisibility and exhaustive small histogram tests, including reflection."""
from itertools import product
from math import comb

if not __debug__:
    raise SystemExit("Run with assertions enabled.")


def moment(row, j, p):
    return sum(x*comb(i, j) for i, x in enumerate(row)) % p


def order(row, p):
    return next((j for j in range(len(row)) if moment(row, j, p)), len(row))


def valuation(a, u, p, bound):
    # At a primitive pu-th root use the monic modulus sum X^(uj), 0 <= j < p.
    v = [x-a[-u+i % u] for i, x in enumerate(a[:-u])]
    for step in range(bound):
        c, r = divmod(sum(v), p)
        if r:
            return step
        for i in range(0, len(v), u):
            v[i] -= c
        for i in range(1, len(v)):
            v[i] += v[i-1]
    return bound


def divisibility():
    good = bad = endpoint = 0
    for p, u in [(3, 1), (3, 3), (3, 9), (5, 1), (5, 5)]:
        for s, b, j in product(range(1, p), (0, 1), range(u+1)):
            for change in (False, True):
                # Prepare leading field labels using coefficients of (X-1)^j.
                a = [0]*(p*u)
                for i in range(u):
                    y = (-1)**(j-i)*comb(j, i) if i <= j else 0
                    a[i] = p
                    a[i+u] = -p
                    for t in range(s+1):
                        a[i+t*u] += 2*y*(-1)**(s-t)*comb(s, t)
                if change and s > 1:
                    a[0] += 2
                    a[u] -= 2
                a = [v*p**b for v in a]
                rows = [[x//p**b for x in a[i::u]] for i in range(u)]
                for row in rows:
                    assert sum(row) == 0
                    assert [x % 2 for x in row] == [1, 1] + [0]*(p-2)
                labels = [moment(row, s, p) for row in rows]
                base = u*((p-1)*b+s)
                actual = valuation(a, u, p, base+u)
                local = all(order(row, p) >= s for row in rows)
                for rho in range(u):
                    expected = local and order(labels, p) >= rho
                    assert expected == (actual >= base+rho)
                    good += int(expected)
                    bad += int(not expected)
                    endpoint += int(s == p-1)
    print("valuation tests, passes, failures, tests with s = p-1:",
          good+bad, good, bad, endpoint)


def mate(a, tau, p):
    return tuple((tau*x) % p for x in reversed(a))


def direct(p, n, tau):
    # Synthetic types 0,...,p-1, with a second type p for label zero.
    # A reflected pair of zero labels must choose the same type.
    out = [set() for _ in range(n)]
    for a in product(range(p), repeat=n):
        if tau and a != mate(a, tau, p):
            continue
        paired_only = tau != 0 and a[n//2] != 0
        variants = range(0, a.count(0)+1, 2 if paired_only else 1)
        for j in range(min(n, order(a, p)+1)):
            for z in variants:
                out[j].add(tuple(sorted(a)[z:]) + (p,)*z)
    return out


def combine(sets):
    ans = {()}
    for choices in sets:
        ans = {tuple(sorted(a+b)) for a in ans for b in choices}
    return ans


def table(p, n, rho, tau, change_sign=True):
    free, middle = [], []
    for x in range(p):
        types = [x] if x else [0, p]
        if tau:
            free.append({tuple(sorted((v, (tau*x) % p if x else v))) for v in types})
            middle.append({(v,) for v in types if tau*x % p == x})
        else:
            free.append({(v,) for v in types})
    while n > 1:
        n //= p
        c, rho = divmod(rho, n)
        ordinary = [set() for _ in range(p)]
        fixed = [set() for _ in range(p)]
        for a in product(range(p), repeat=p):
            if order(a, p) < c:
                continue
            z = moment(a, c, p)
            ordinary[z].update(combine(free[t] for t in a))
            if tau and a == mate(a, tau, p):
                deps = [free[t] for t in a[:p//2]] + [middle[a[p//2]]]
                fixed[z].update(combine(deps))
        free, middle = ordinary, fixed
        if change_sign:
            tau *= (-1)**c
    return set().union(*(middle if tau else free))


def histograms():
    comparisons = records = changed = 0
    for p, n in [(3, 9), (5, 5)]:
        for tau in (0, 1, -1):
            for rho, expected in enumerate(direct(p, n, tau)):
                assert table(p, n, rho, tau) == expected
                comparisons += 1
                records += len(expected)
                if tau and n > p and table(p, n, rho, tau, False) != expected:
                    changed += 1
    assert changed
    print("histogram comparisons, distinct records summed, wrong-sign mismatches:",
          comparisons, records, changed)


if __name__ == "__main__":
    divisibility()
    histograms()
