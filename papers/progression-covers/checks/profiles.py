"""Finite checks for the prime-profile argument.  Python 3.11, standard library."""
from cmath import exp, pi
from fractions import Fraction as F
from itertools import accumulate, product
from math import comb, gcd, isqrt, lcm


def cyclic_divisible(a, k):
    # At every non-final step take the unique zero-sum primitive.
    for q in range(k):
        if sum(a):
            return False
        b = list(accumulate(a))
        if q + 1 == k:
            return True
        t, d = divmod(sum(b), len(b))
        if d:
            return False
        a = [x - t for x in b]
    return True


def level(a, p):
    for r in range(p):
        if sum(comb(j, r) * x for j, x in enumerate(a)) % p:
            return r
    return p


def check_replacement(a, b):
    # Clear all denominators by pH. Compare both marginal sums.
    p = len(a)
    h = sum(x for x in a if x > 0)
    q = sum(x > 0 for x in a)
    assert h > p * max(map(abs, b))
    rows = [[h + y * (p * (x > 0) - q) for x in a] for y in b]
    assert all(min(row) >= 0 and sum(row) == p*h for row in rows)
    assert all(sum(col) == p*h for col in zip(*rows))
    assert [sum(t*x for t, x in zip(row, a)) for row in rows] == [p*h*y for y in b]


def check_prime(p, cap):
    # R(j) = -j is enough by relabelling. Try every even parity pattern.
    best = {}
    high = {}
    checks = legal = 0
    for head in product(range(-cap, cap+1), repeat=p-1):
        a = head + (-sum(head),)
        mx = max(map(abs, a))
        if mx > cap:
            continue
        rmax = min(p-1, level(a, p))
        for r in range(1, p):
            l = 1 + (r % 2)
            assert cyclic_divisible([p**l*x for x in a], l*(p-1)+r) == (r <= rmax)
            checks += 1
        parity = tuple(x % 2 for x in a)
        for flag in (0, 1, -1):
            if flag and not all(x == flag * a[-j] for j, x in enumerate(a)):
                continue
            for r in range(1, rmax+1):
                key = (parity, flag, r)
                best[key] = min((mx, a), best.get(key, (mx, a)))
                high[key] = max((sum(map(abs, a)), a), high.get(key, (0, a)))
                legal += 1
    moves = 0
    for key, (mx, b) in best.items():
        total, a = high[key]
        if total > 2*p*mx:
            check_replacement(a, b)
            moves += 1
    if cap >= p:
        assert len(best) == (2**(p-1) + 2*2**((p-1)//2)) * (p-1)
    print("p, cap, divisions, legal, minima, replacements", p, cap, checks, legal, len(best), moves)
    return moves


def fixed_site():
    tests = 0
    for p in (3, 5, 7, 11, 13, 17, 19, 23):
        for mask in range(1 << (p//2)):
            labels = [i+1 for i in range(p//2) if mask >> i & 1]
            for sign in (-1, 1):
                a = [0]*p
                for j, i in enumerate(labels):
                    a[i] = p * (-1)**j
                    a[-i] = sign*a[i]
                a[0] = -sum(a)
                assert a[0]%2 == 0 and not sum(a) and max(map(abs,a)) <= 2*p
                assert all(a[-j] == sign*x and x%p == 0 for j,x in enumerate(a))
                assert [i for i in range(1, p//2+1) if a[i]%2] == labels
                if p == 7 and len(labels) == 3 and sign == 1:
                    assert abs(a[0]) == 14 and p*2*len(labels) == 42 > 4*p
                tests += 1
    print("balanced starts", tests)


def mu(m):
    t = 1
    for j in range(2, isqrt(m)+1):
        if m % j == 0:
            m //= j
            if m % j == 0:
                return 0
            t = -t
    return -t if m > 1 else t


def check_sieve(P, z, H):
    k = P*P
    phi = {m: sum(gcd(i, m)==1 for i in range(1, m+1)) for m in range(1, z+1)}
    G = sum(F(mu(m)**2, phi[m]) for m in phi)
    weight = {d: d * sum(F(mu(m//d)*mu(m), phi[m])/G
                          for m in range(d, z+1, d)) for d in phi}
    assert weight[1] == 1 and all(abs(x) <= d for d, x in weight.items())
    assert sum(a*b/lcm(d,e) for d,a in weight.items() for e,b in weight.items()) == 1/G
    close = 0
    major = err = 0.0
    for j in range(P+1, 2*P+1):
        t = (k-1) % (j-1)
        w = sum(a for d,a in weight.items() if not j%d)**2
        y = exp(2j*pi*t/(j-1))
        f = abs(sum(y**h for h in range(H))/H)**2
        g = sum((H-abs(h))*y**h for h in range(1-H,H))/H**2
        err = max(err, abs(f-g))
        if 2*H*min(t,j-1-t) <= j-1 and all(j % d for d in range(2, isqrt(j)+1)):
            assert w == 1 and f >= 4/pi**2 - 1e-10
            close += 1
        major += float(w)*f
    assert err < 1e-10 and close <= major*pi**2/4 + 1e-8
    print("P, z, H, near primes, rounded numerical upper bound", P, z, H, close, round(major*pi**2/4, 3))


if __name__ == "__main__":
    assert sum(check_prime(p, cap) for p, cap in ((3, 12), (5, 9), (7, 2))) > 0
    fixed_site()
    for P in (1000, 5000):
        check_sieve(P, 19, 9)
