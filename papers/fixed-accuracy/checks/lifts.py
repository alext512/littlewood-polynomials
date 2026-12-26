"""Shortened towers, common lifts and finite loss bounds. Python 3.11."""
from itertools import product
from math import factorial

if not __debug__:
    raise SystemExit("Run with assertions enabled.")


def mul(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                c[i + j] += x * y
    return c


def geom(q, w):
    return [int(i % w == 0) for i in range(q - w + 1)]


def remainder(a, monic):
    work = a[:]
    while len(work) >= len(monic):
        start = len(work) - len(monic)
        x = work.pop()
        if x:
            for j, c in enumerate(monic[:-1]):
                work[start + j] -= x * c
    return work + [0] * (len(monic) - 1 - len(work))


def binary_reference(n, poly):
    # Long division over F_2 with one bit per coefficient.
    z = (1 << n) - 1
    mask = sum((x & 1) << j for j, x in enumerate(poly))
    ans = [0] * (n + 1 - len(poly))
    while z:
        j = z.bit_length() - len(poly)
        assert j >= 0
        z ^= mask << j
        ans[j] = 1
    assert ans == ans[::-1]
    return ans


def local_lift(raw, q, w, others, grade, paired):
    # Invert 1+...+X^((d-1)t) by an inverse exponent modulo q.
    # The product with this inverse is 1 plus whole q-cycles.
    g = grade
    a = raw[:]
    mask = [1]
    for s, t in others:
        d = s // t
        g -= s - t
        mask = mul(mask, geom(s, t))
        a = [sum(a[(i - d*t*j) % q] for j in range(pow(d, -1, q)))
             for i in range(q)]
    if not paired:
        return mul(mask, a + [0] * (g + 1 - q)), 0, 0
    dirty = int(any(a[i] != a[(g-i) % q] for i in range(q)))
    mins = [min(a[i::w]) for i in range(w)]
    a = [x - mins[i % w] for i, x in enumerate(a)]
    assert all(x == a[(g-i) % q] for i, x in enumerate(a))
    spare = [i for i in range(q)
             if (2*i-g) % q == 0 and (g % 2 or (g//2) % q != i)]
    assert len(spare) <= 1
    adjust = bool(spare and a[spare[0]] % 2)
    if adjust:
        for i in range(spare[0] % w, q, w):
            a[i] += 1
    lift = [0] * (g + 1)
    for i, x in enumerate(a):
        j = (g-i) % q
        if j < i:
            continue
        if j == i:
            if x % 2:
                assert g % 2 == 0 and (g//2) % q == i
                lift[g//2] += 1
            x //= 2
        lift[i] += x
        lift[g-i] += x
    assert lift == lift[::-1]
    return mul(mask, lift), dirty, int(adjust)


def experiment():
    n = 64 * 9 * 5
    totals = [0, 0, 0, 0]
    for deficit, top in [(1, 1), (2, 4), (5, 8), (8, 8), (9, 8), (15, 8)]:
        k = 31 + deficit
        poly = [1]
        for _ in range(k):
            poly = mul(poly, [1, -1])
        for g in (1, 2, 4, 8):
            for _ in range(8//g - (g <= top)):
                poly = mul(poly, geom(2*g, g))
        assert len(poly)-1 == 64 - (2*top - deficit)
        for q, w, power in [(3, 1, 8), (9, 3, 2), (5, 1, 4)]:
            for _ in range(power):
                poly = mul(poly, geom(q, w))
        reference = binary_reference(n, poly)
        grade = len(reference) - 1
        for paired, w2, w3, w5 in product((False, True),
                (2**j for j in range(top.bit_length())), (1, 3, 9), (1, 5)):
            towers = [(2*top, w2), (27, w3), (25, w5)]
            change = [0] * (grade + 1)
            desired = []
            for q, w in towers:
                data = [((k+4)*i + i*i + 3) % 103 for i in range(q)]
                if paired:
                    data = [x + data[(grade-i) % q] for i, x in enumerate(data)]
                # Deliberately move within the quotient before lifting.
                raw = [x + (13*(i % w)+k) % 23 for i, x in enumerate(data)]
                others = [v for v in towers if v[0] != q]
                add, dirty, adjusted = local_lift(raw, q, w, others, grade, paired)
                totals[2] += dirty
                totals[3] += adjusted
                assert len(add) == len(change)
                change = [v+x for v, x in zip(change, add)]
                desired.append((raw, geom(q, w)))
            for raw, modulus in desired:
                assert remainder(change, modulus) == remainder(raw, modulus)
                totals[1] += 1
            quotient = [v+2*x for v, x in zip(reference, change)]
            result = mul(poly, quotient)
            assert len(result) == n and all(x % 2 for x in result)
            if paired:
                assert result[::-1] == [(-1)**k*x for x in result]
            totals[0] += 1
    assert min(totals) > 0
    print("lifts, quotient checks, shifted reversals, fixed-label adjustments:", *totals)


def losses():
    for i in range(1, 10):
        z = 2**i
        length = 4*(i+4)*z
        a, b = z**length, (z+1)**length
        assert 24*z*z*a <= b                       # Poisson tail
        assert 1024*length*z*a <= b                # binary extension
        assert 768*z*(length+1) <= 2**length       # odd tail
    count = 0
    for p in range(3, 200, 2):
        if any(p % d == 0 for d in range(2, p)):
            continue
        t = p
        while t <= 320:
            if t >= 32:
                # Substitute C (7) in C (13) and clear the radical and powers.
                left = p * factorial(t-1) * (8*p)**t
                right = 3*t*t**(2*t)
                assert left**(p-1)*p**(2*t) <= right**(p-1)*(p-1)**((p-1)*t//2)
                count += 1
            t *= p
    print("accuracy choices, single odd-level bounds:", 9, count)


if __name__ == "__main__":
    experiment()
    losses()
