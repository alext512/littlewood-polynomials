"""Parts E-F. Finite tests of coordinate changes, local cuts and cell rules.

The small interval models use scaled thresholds. Their choices of operations
test the resulting partitions and arithmetic, independently of any phase test.
"""
from fractions import Fraction
from itertools import combinations
from math import comb, factorial, gcd, isqrt, prod
from random import Random
import sys

if not __debug__:
    sys.exit("Run without -O so that all tests are enabled.")


def refrozen():
    """Part E. Compare leading denominators on nonnested progressions."""
    tests = maxden = 0
    for p in (3, 5, 7):
        for e in (5, 20, 80):
            m0, m = 2**8 * 11, 4 * 11**e
            assert gcd(p, m * m0) == 1
            base = gcd(m, m0)
            for v in range(1, 6):
                for t0 in range(p):
                    z = 5 + base * t0

                    def common(i):
                        return Fraction((i - 5)**(v + 2), base**(v + 2))

                    def diff(y):
                        i = z + m * (t0 + p * y)
                        assert common(i).denominator == 1
                        local = common(i) + comb(t0 + p * y, v)
                        return local - common(i)

                    lead = sum((-1)**(v-t) * comb(v, t) * diff(t)
                               for t in range(v + 1)) / factorial(v)
                    assert lead == Fraction(p**v, factorial(v))
                    assert all(common(5 + m0 * i).denominator == 1 for i in range(9))
                    orig = lead / (p * m)**v
                    assert orig == Fraction(1, m**v * factorial(v))
                    maxden = max(maxden, orig.denominator.bit_length())
                    tests += 1
    assert (tests, maxden) == (225, 1401)
    print("frozen labels nonnested steps, largest original denominator bits", tests, maxden)


def moment(indices):
    indices = tuple(indices)
    return tuple(sum(comb(i, r) for i in indices) for r in range(4))


def local_cuts():
    """Part F, section 1. Local restarts, whole removals and affine transport."""
    rnd = Random(479)
    counts = [0] * 4
    outer = 8
    for trial in range(250):
        step = rnd.randint(2, 12)
        m = rnd.randint(600, 1800)
        cells = {z: [] for z in range(step)}
        seen = set()

        def visit(indices, depth, z):
            n = len(indices)
            assert all(i % step == z for i in indices)
            if n <= outer:
                cells[z].append((0, indices))
                return
            short = rnd.randrange((n + 1) // 2)
            stop = n - rnd.randrange(n // 4 + 1)
            for part in (indices[:short], indices[short:stop]):
                if not part:
                    continue
                if len(part) <= outer:
                    cells[z].append((0, part))
                elif 2 * len(part) < n:
                    assert (len(part) << (depth + 1)) < len(range(z, m, step))
                    visit(part, depth + 1, z)
                else:
                    assert Fraction(2, n) * len(part) >= 1
                    cells[z].append((1 + (depth > 0), part))
            if stop < n:
                cells[z].append((3, indices[stop:]))

        for z in cells:
            visit(list(range(z, m, step)), 0, z)
        masks = [(p, rnd.randrange(p)) for p in (2, 3, 4, 6) if step % p == 0]
        x = [rnd.randrange(2) for _ in range(m)]
        totals = [0] * 4
        for z, parts in cells.items():
            if any(z % p == r for p, r in masks):
                parts = [(3, list(range(z, m, step)))]
            for typ, part in parts:
                counts[typ] += 1
                assert not seen.intersection(part)
                seen.update(part)
                assert part == list(range(part[0], part[-1] + 1, step))
                local = moment(i for i, j in enumerate(part) if x[j])
                for k in range(4):
                    col = [comb(part[0] + step * r, k) for r in range(4)]
                    for value in local:
                        totals[k] += value * col[0]
                        col = [b - a for a, b in zip(col, col[1:])]
        assert seen == set(range(m))
        assert tuple(totals) == moment(i for i, bit in enumerate(x) if bit)
    assert counts == [1827, 808, 1444, 3588]
    print("partitions", trial + 1, "deferred, immediate, local, literal", counts)


def ceildiv(x, y):
    return -(-x // y)


def scales():
    """Exercise Part F (5), (7) and (13) with integer bounds."""
    direct = larger = height = bands = 0
    for b in (320, 409):
        for L in (1 << b, (1 << b) + 41):
            s = (2 * L - 1).bit_length()
            for d in (1, isqrt(L), L // s**6, L, L*s, L*isqrt(L), L**2 // (s << 180)):
                u = 1
                while d * s * 4**(u - 1) < L*L:
                    u += 1
                assert u == 1 or d * s * 4**(u - 2) < L*L
                X = max(L * s*s, d * s * u)
                J0 = 4 * (1 + isqrt(X - 1) // 4)
                assert (J0 - 4)**2 < X <= J0**2
                assert J0**2 >= d*s*u and 4**(u - 1) * J0**2 >= L*L
                assert s**3*u + ceildiv(d*s*u, J0) + ceildiv(L*s*s, J0) <= 3*J0
                # A finite example in the literal fallback. The general
                # digit formula need not be positive at a specific length.
                if L == 1 << 320 and d == L:
                    assert (2 * J0**2) // (2**32 * d) == 0
                J = J0
                if J**2 < d*s * 2**48:
                    # Scaled test only, to exercise large digit counts.
                    J *= 2**28
                    larger += 1
                else:
                    direct += 1
                g = 2
                while J * (1 << g) < 2**15 * d * g:
                    g += 1
                B = 1 << g
                A = ceildiv(128*d, J)
                assert g <= s and B*J <= 2**16 * (d + J) * g
                assert 2**20 * (s * (A + ceildiv(16*B, g)) + 16*B) < J < L // 2**40
                for H in (2*J, 2*J + 1, isqrt(2*J*L), L // 2, L - 1):
                    U = H // 2**15
                    w = min(H // (s*s), H*J // (2**32 * d))
                    assert w >= 8*s
                    assert H*s <= w * 2**34 * (s**3 + ceildiv(d*s, J))
                    assert (H - U + 1) * 2**16 <= (2**16 - 1) * H
                    depthbits = 0
                    height += 1
                    for j in range(1, g + 1):
                        Y = 1 << j
                        t = g - j + 24
                        h = ceildiv(J*Y, 2**16 * j)
                        W = w*t
                        assert W < H // 16 and h > A and (1 << (t - 1))*h >= d
                        E = (3*h*U + 2*s*d + 4*A*s*ceildiv(16*B, g)
                             + 4*h*s*ceildiv(16*Y, j) + 3*d*w*ceildiv(16*Y, j))
                        assert 8 * (6*h*U + E) < h*H
                        assert 4 * (3*s + W) < H
                        depthbits += s * t * (1 + ceildiv(16*Y, j))
                        bands += 1
                    assert depthbits <= 2**40 * (s**3 + ceildiv(d*s, J))
    assert (direct, larger, height, bands) == (12, 16, 140, 20390)
    print("scales direct", direct, "enlarged", larger, "heights", height, "bands", bands)


def vp(x, p):
    assert x
    v = 0
    while x % p == 0:
        v += 1
        x //= p
    return v


def coefficients(nodes, z, step, p):
    """Expand the numerator of each Lagrange polynomial after substitution."""
    for y in nodes:
        r = [1]
        q = 1
        for a in nodes:
            if a != y:
                q *= y - a
                r = [(z - a) * c + step * c0 for c, c0 in zip(r + [0], [0] + r)]
        assert all(not c or vp(c, p) >= vp(q, p) + v for v, c in enumerate(r))


def off_class():
    """Check Part F (8) and the minimum determinant valuation after removal."""
    tests = success = fail = strict = multiple = 0
    for p, h in ((2, 0), (2, 1), (2, 2), (2, 3), (3, 2), (5, 1)):
        power = p**h
        for d in range(1, 5):
            steps = {z: power * (p * (z % 2) + 1) for z in range(power)}
            rows = {z: tuple(z + steps[z] * t for t in range(d)) for z in steps}
            universe = sum(rows.values(), ())
            costs = {(i, j): vp(i - j, p) for i in universe for j in universe if i != j}

            def det(nodes):
                return sum(costs[a, b] for a, b in combinations(nodes, 2))

            def test(nodes, z):
                v = det(nodes)
                return all(det(nodes[:j] + (z,) + nodes[j+1:]) >= v for j in range(d))

            for r in range(1, min(4, power) + 1):
                for labels in combinations(range(power), r):
                    sites = sum((rows[z] for z in labels), ())
                    old = min(det(y) for y in combinations(sites, d))
                    for z in labels:
                        tests += 1
                        rest = tuple(x for x in sites if x % power != z)
                        chosen = next((v for v in combinations(rest, d) if test(v, z)), None)
                        if chosen is not None:
                            coefficients(chosen, z, steps[z], p)
                            success += 1
                            multiple += len({x % power for x in chosen}) < d
                        else:
                            fail += 1
                            if rest:
                                new = min(det(y) for y in combinations(rest, d))
                                assert new > old
                                strict += 1
    assert (tests, success, multiple, fail, strict) == (5844, 3188, 118, 2656, 2540)
    print("off-class tests", tests, "pass", success, "using repeated row", multiple,
          "fail", fail, "nonempty strict increases", strict)


def pooled():
    """Exercise different depths, holes, projections and coordinate changes."""
    rng = Random(550417)
    primes = (2, 3, 5)

    def prefix(cell, p):
        c, step = cell
        depth = vp(step, p)
        return depth, c % p**depth

    def sites(cells, m):
        out = [i for c, step in cells for i in range(c, m, step)]
        assert len(out) == len(set(out))
        return set(out)

    def labels(cell):
        return tuple(prefix(cell, p) for p in primes)

    def fibers(rows, p):
        return set(prefix(cell, p) for cell in rows)

    ref = prj = multi = mixed = pooled_count = 0

    def run(m, initial):
        nonlocal ref, prj, multi, mixed, pooled_count
        active = sorted(initial)
        universe = sites(active, m)
        done = []
        added = {p: len(fibers(active, p)) for p in primes}
        round_no = 0
        while active:
            round_no += 1
            assert round_no <= m.bit_length() + 2
            assert len(active) <= prod(added.values())
            assert all(len(fibers(active, p)) <= added[p] for p in primes)
            assert len(set(map(labels, active))) == len(active)
            remaining = set(active)
            children = []
            while remaining:
                cell = rng.choice(sorted(remaining))
                c, step = cell
                if c + step >= m or (step > 1 and rng.randrange(8) == 0):
                    done.extend(range(c, m, step))
                    remaining.remove(cell)
                    continue
                ps = [p for p in primes if step % p == 0]
                if ps and rng.randrange(4) == 0:
                    G = rng.choice(ps)
                    if rng.randrange(2) and step // G > 1:
                        G *= rng.choice([p for p in primes if (step // G) % p == 0])
                    r = c % G
                    take = {T for T in remaining if not T[1] % G and T[0] % G == r}
                    new = [((z - r) // G, M // G) for z, M in sorted(take)]
                    for p in primes:
                        seen = {}
                        for old, fresh in zip(sorted(take), new, strict=True):
                            key = prefix(old, p)
                            assert seen.setdefault(key, prefix(fresh, p)) == prefix(fresh, p)
                        assert len(fibers(new, p)) <= len(fibers(take, p))
                    m1 = ceildiv(m - r, G)
                    got = run(m1, new)
                    assert {r + G*i for i in got} == sites(take, m)
                    done.extend(r + G*i for i in got)
                    prj += 1
                    multi += len(take) > 1
                    mixed += any(G % p == 0 and G % q == 0 for p, q in combinations(primes, 2))
                else:
                    p = rng.choice(primes)
                    take = {T for T in remaining if prefix(T, p) == prefix(cell, p)}
                    repl = [(z + i*M, p*M) for z, M in sorted(take)
                            for i in range(p) if z + i*M < m]
                    assert sites(take, m) == sites(repl, m)
                    for q in primes:
                        if q == p:
                            assert len(fibers(repl, q)) <= p
                        else:
                            assert fibers(repl, q) == fibers(take, q)
                    added[p] += p
                    children.extend(repl)
                    ref += 1
                    pooled_count += len(take) > 1
                remaining -= take
            active = children
        assert set(done) == universe and len(done) == len(universe)
        return universe

    for m in range(93, 619, 4):
        assert run(m, [(0, 1)]) == set(range(m))
    assert (ref, pooled_count, prj, multi, mixed) == (6712, 4401, 1985, 1142, 684)
    print("partitions", len(range(93, 619, 4)), "refinements", ref,
          "pooled", pooled_count, "projections", prj,
          "multi-cell", multi, "mixed modulus", mixed)


if __name__ == "__main__":
    refrozen()
    local_cuts()
    scales()
    off_class()
    pooled()
