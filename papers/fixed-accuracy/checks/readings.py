"""Direct power sums versus normalized rows at odd and binary levels."""
from fractions import Fraction as Q
from math import comb, factorial

if not __debug__:
    raise SystemExit("Run with assertions enabled.")


def mul(a, b):
    out = [0] * (len(a)+len(b)-1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y:
                    out[i+j] += x*y
    return out


def root(poly, p, s):
    # First fold onto the full cycle, then remove the last child in each row.
    w = s//p
    cyc = [0]*s
    for i, x in enumerate(poly):
        cyc[i % s] += x
    return [x-cyc[s-w+i % w] for i, x in enumerate(cyc[:-w])]


def power(poly, n, p, s):
    out = [1]
    while n:
        if n & 1:
            out = root(mul(out, poly), p, s)
        poly = root(mul(poly, poly), p, s)
        n //= 2
    return out


def factor(g, e, sign=-1):
    return [comb(e, j//g)*sign**(j//g) if j % g == 0 else 0
            for j in range(e*g+1)]


def exact(a, divisor):
    assert all(x % divisor == 0 for x in a)
    return [x//divisor for x in a]


def moment(a, degree, p, s):
    return root([x*i**degree for i, x in enumerate(a)], p, s)


def odd():
    count = 0
    for p, a in [(3, 1), (3, 2), (3, 3), (3, 4), (5, 2), (5, 3), (7, 2)]:
        q = p**a
        for k in (q+1, 2*q+7):
            e, rem = divmod(k+1-q//p, q-q//p)
            for multiplier in ([1], [1, -3, 4, -5, 2]):
                poly = mul(factor(1, k), multiplier)
                for j in range(1, a):
                    phi = [int(i % p**(j-1) == 0)
                           for i in range((p-1)*p**(j-1)+1)]
                    for _ in range(p**(a-j)-1):
                        poly = mul(poly, phi)
                for i in range(1, a+1):
                    s = p**i
                    t = q//s
                    for j in range(t-1):
                        assert not any(moment(poly, j, p, s))
                    row = root(mul(multiplier, factor(1, rem)), p, s)
                    for j in range(i):
                        base = factor(p**j, (s-s//p)//p**j)
                        unit = exact(root(base, p, s), p)
                        row = root(mul(row, power(unit, t if j else e*t, p, s)), p, s)
                    f = (t-1)//(p-1) - (a-i)
                    for scale in (q+4, 1024):
                        cost = Q(q*q*p**e, p*scale)
                        target = Q(factorial(t-1)*p**f, t**(2*t))*cost**t
                        actual = moment(poly, t-1, p, s)
                        assert [Q(s*x, scale**t) for x in actual] == [target*x for x in row]
                    count += 1
    print("odd rows, two scales per row:", count)


def digit(m):
    return sum((m >> i) << i for i in range(m.bit_length()))


def powers(m):
    return [2**j for j in range(m.bit_length())]


def unit(T, m, top, g):
    e = (T-digit(m)+2*top)//g
    base = exact(root(factor(1, g), 2, 2*g), 2)
    result = power(base, e, 2, 2*g)
    for h in powers(g-1):
        a = exact(root(factor(h, g//h, 1), 2, 2*g), 2)
        result = root(mul(result, power(a, m//g, 2, 2*g)), 2, 2*g)
    return result


def binary():
    count = fractional = zero = small = large = 0
    for m in (1, 2, 3, 4, 6, 8, 12, 16):
        T = 128
        H = m & -m
        for top in powers(H):
            for J in range(1, 2*top):
                a = 2*top-J
                r = a-1
                k = T-1-digit(m)+J
                poly = factor(1, k)
                for h in powers(m):
                    poly = mul(poly, factor(h, m//h-(h <= top), 1))
                assert len(poly)-1 == T-a
                options = [factor(1, r, 1)]
                if r >= top:
                    options.append(mul(factor(top, 1, 1), factor(1, r-top, 1)))
                for mult in options:
                    word = mul(poly, mult)
                    assert word[::-1] == [(-1)**k*x for x in word]
                    last = None
                    for j, g in enumerate(reversed(powers(top))):
                        t = m//g
                        E = T//g+t-digit(t)-t.bit_count()+sum(
                            h//g-1 for h in powers(top) if h > g)
                        for degree in range(t-1):
                            assert not any(moment(word, degree, 2, 2*g))
                        actual = moment(word, t-1, 2, 2*g)
                        norm = factorial(t-1)*(-g)**(t-1)*2**E
                        row = [Q(x, norm) for x in actual]
                        assert row[::-1] == [(-1)**(k+t)*x for x in row]
                        assert all((x*2**(-(-a//g))).denominator == 1 for x in row)
                        if j == 0:
                            assert all(x.denominator == 1 for x in row)
                            if r < g:
                                small += 1
                                assert all(x % 2 for x in row)
                            else:
                                large += 1
                                zero += int(not any(row))
                        fractional += int(any(x.denominator > 1 for x in row))
                        left = root(mul(row, factor(1, a)), 2, 2*g)
                        right = root(mul(mult, unit(T, m, top, g)), 2, 2*g)
                        assert left == [2*x for x in right]
                        # Compare the direct normalization at y = 257 with the recurrence.
                        X = Q(4**(t-1)*factorial(t-1)*g**t*2**E, 257**t)
                        if last is not None:
                            b = Q((t//2)*comb(t, t//2), 2**(2*t-1-(t//2).bit_count()))
                            assert X == 2**j * b * last**2
                        last = X
                        count += 1
    assert min(fractional, zero, small, large) > 0
    print("binary rows, fractional rows, zero tops:", count, fractional, zero)
    print("top tests below and at or above the top half-size:", small, large)


def units():
    odd_tests = binary_tests = 0
    for p, limit in [(3, 5), (5, 4), (7, 3)]:
        for i in range(3, limit+1):
            s = p**i
            phi = s - s//p
            a = exact(root(factor(1, phi), p, s), p)
            for j in range(1, i-1):
                b = exact(root(factor(p**j, phi//p**j), p, s), p)
                assert all((x-y) % p**(i-j-1) == 0 for x, y in zip(a, b))
                odd_tests += 1
    for m in (8, 12, 16, 24, 32, 48, 64):
        top = m & -m
        for g in powers(top)[2:]:
            a = unit(1024, m, top, g)
            for M in powers(g)[1:]:
                if M >= top:
                    continue
                small = unit(1024//M, m//M, top//M, g//M)
                b = [small[i//M] if i % M == 0 else 0 for i in range(g)]
                assert all((x-y) % (top//M) == 0 for x, y in zip(a, b))
                binary_tests += 1
    print("unit comparisons at odd and binary levels:", odd_tests, binary_tests)


if __name__ == "__main__":
    odd()
    binary()
    units()
