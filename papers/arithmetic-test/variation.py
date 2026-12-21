"""Exact small checks for smoothing, variation and convolution.
Run python -I -B variation.py under Python 3.11 or later with assertions.
These checks illustrate the arguments. The asymptotic proofs use no test data.
"""
from fractions import Fraction as Q
from itertools import product
from math import prod
from time import process_time


def smooth(seq, d):
    # Input constant on equal half-open intervals. Even extension at ends.
    n = len(seq)
    def cell(j):
        a = j % (2*n)
        return seq[min(a, 2*n-1-a)]
    def val(t):
        lo, hi = t-d, t+d
        return sum(cell(j)*(min(hi, Q(j+1, n))-max(lo, Q(j, n)))
                   for j in range(int(lo*n//1), int(hi*n//1)+1))/(2*d)
    # All knots of the moving mean, then exact linear integration.
    knots = {Q(0), Q(1)}
    for j in range(-n, 2*n+1):
        for y in [Q(j, n)+d, Q(j, n)-d]:
            if 0 < y < 1:
                knots.add(y)
    pts = [(t, val(t)) for t in sorted(knots)]
    area = moment = absolute = 0
    for (t, a), (u, b) in zip(pts, pts[1:]):
        z = u-t
        assert abs(b-a)*d <= z and max(abs(a), abs(b)) <= 1
        area += z*(a+b)/2
        moment += z*t*(a+b)/2 + z*z*(a+2*b)/6
        if a*b >= 0:
            absolute += z*(abs(a)+abs(b))/2
        else:
            absolute += z*(a*a+b*b)/(2*abs(b-a))
    m = Q(sum(seq), n)
    assert area == m and 1-absolute >= min(d, 1-abs(m))/4
    before = Q(sum((2*j+1)*v for j, v in enumerate(seq)), 2*n*n)
    assert abs(moment-before) <= d*d
    return 1-absolute, moment-before


def jumps():
    count = 0
    for n in range(1, 6):
        for seq in product((-1, 0, 1), repeat=n):
            for d in (Q(1, 19), Q(1, 6), Q(3, 7)):
                smooth(seq, d)
                count += 1
    for a in range(9, 23):
        d = Q(1, a)
        assert smooth((1, -1, 1, -1), d) == (3*d, d*d/3)
    print("smoothed words", count, "jump examples", 14)


def pair_argument():
    # m(u,v) is a mean in units of 1/100. Compare a common three-site tail.
    # D < 2/3 in actual units gives the strict ceiling 1 on good pairs.
    group = (-100, -99, -55, -54, 46, 47, 98, 99, 100)
    cases = nonconstant = 0
    for first in product(group, repeat=3):
        for other in product(group, repeat=3):
            a, b = sum(first), sum(other)  # triple the means
            D = abs(a-b)
            if not (0 < D < 200):
                continue
            err = [abs(3*x-a)+abs(3*y-b)
                   for x, y in zip(first, other, strict=True)]
            if 8*sum(err) >= 3*D:
                continue
            cases += 1
            nonconstant += int(len(set(first)) > 1 and len(set(other)) > 1)
            good = sum(12*(100-min(abs(x), abs(y))) >= D
                       for x, y in zip(first, other, strict=True))
            assert 2*good >= len(first)
    assert cases and nonconstant
    print("common-tail pairs", cases, "both nonconstant", nonconstant)


def scatter(J, primes, pad, n):
    # Integer input in units of 1/32. Work on the whole line before
    # clipping to n. Zero extension and the displacement are both tested.
    x = [(11*i+5)%27-13 for i in range(n-pad)]
    l = [30-abs(v) for v in x]
    moduli = primes + [a*b for a in primes for b in primes if a < b]
    period = prod(moduli)
    def conv(v, mods=moduli):
        for p in mods:
            out = [0]*(len(v)+J*(p-1))
            # Moving sums on each progression.
            for j in range(len(out)):
                z = out[j-J] if j >= J else 0
                if j < len(v):
                    z += v[j]
                if j >= p*J:
                    z -= v[j-p*J]
                out[j] = z
                # out[j] is the sum of input[j - i*J] over 0 <= i < p.
            assert sum(out) == p*sum(v)
            v = out
        return v
    x1, l1 = conv(x), conv(l)
    assert prod(primes) > n
    # Uniform marginals from individual shifts are insufficient.
    bare = conv([1], [5, 7])
    assert len({sum(bare[j::5]) for j in range(5)}) == 1
    assert len({sum(bare[j::7]) for j in range(7)}) == 1
    assert len({sum(bare[j::35]) for j in range(35)}) > 1
    assert len(x1) == n-pad+J*sum(p-1 for p in moduli)
    # Indexed corrections h_p = g_p / S. Their summed sup is 1/2.
    H = 2*len(primes)
    def h(p, j):
        return int(j % p == 0)-int(j % p == p-1)
    y = [H*a+b*sum(h(p, j) for p in primes)
         for j, (a,b) in enumerate(zip(x1,l1,strict=True))]
    scale = H*period
    assert max(map(abs,y)) <= 31*scale
    if len(y) <= n:
        # The retained data, and all excluded cyclic means after removing
        # their constant part, are exact when all the shifts fit.
        for r in range(J):
            assert sum(y[r::J]) == scale*sum(x[r::J])
        for p in primes:
            for r in range(p):
                assert p*sum(y[r::p]) == period*(H*sum(x)+h(p,r)*sum(l))
    else:
        # End losses in absolute sums. The same calculation controls
        # all primitive moments against bounded test functions.
        tail = len(y)-n
        err = 31*scale*tail
        for r in range(J):
            assert abs(sum(y[r:n:J])-scale*sum(x[r::J])) <= err
        for p in primes:
            for r in range(p):
                target = period*(H*sum(x)+h(p,r)*sum(l))
                assert abs(p*sum(y[r:n:p])-target) <= p*err
    print("grid", n, "discarded product", prod(primes), "longest shift",
          len(y)-len(x), "clipped", max(len(y)-n, 0))


def main():
    if not __debug__:
        raise RuntimeError("run without -O")
    start = process_time()
    jumps()
    pair_argument()
    for pad in (0, 7200):
        scatter(3, [5,7,11,13,17,19], pad, 9301)
    for i in range(501, 1000):
        a = Q(i, 1000)
        x = a*(2*a-1)
        assert x/a-x == Q(1,8)-2*(a-Q(3,4))**2
    print("verified", process_time()-start, "CPU seconds")


if __name__ == "__main__":
    main()
