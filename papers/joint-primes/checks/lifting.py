"""Integral interpolation and the cyclic test on 28 reduced instances.

Polynomials are integer lists in ascending order. These small parameters
test the algebra at one and at the specified roots independently of any
asymptotic sign existence theorem.
"""

from math import comb, prod


def add(a, b):
    out = a + [0] * max(0, len(b) - len(a))
    for j, v in enumerate(b):
        out[j] += v
    return out


def scale(a, c):
    return [v*c for v in a]


def multiply(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, u in enumerate(a):
        if u:
            for j, v in enumerate(b):
                out[i+j] += u*v
    return out


def remainder(a, monic):
    assert monic[-1] == 1
    degree = len(monic) - 1
    out = a.copy()
    while len(out) > degree:
        high = out.pop()
        start = len(out) - degree
        if high:
            for j in range(degree):
                out[start+j] -= high*monic[j]
    return out + [0] * (degree - len(out))


def power_x(exponent, monic):
    out, base = [1], [0, 1]
    while exponent:
        if exponent & 1:
            out = remainder(multiply(out, base), monic)
        base = remainder(multiply(base, base), monic)
        exponent >>= 1
    return out


def y_power(h):
    return [(-1)**(h-i) * comb(h, i) for i in range(h+1)]


def jet(a, h):
    return sum(v*comb(i, h) for i, v in enumerate(a))


def integral_quotient(step, p, target):
    # Solve step * v = target in Z[X]/Phi_p by fraction-free elimination.
    degree = p-1
    phi = [1]*p
    cols = [remainder([0]*j + step, phi) for j in range(degree)]
    matrix = [[col[i] for col in cols] + [v] for i, v in enumerate(target)]
    denom = 1
    for j in range(degree):
        pivot = next(i for i in range(j, degree) if matrix[i][j])
        matrix[j], matrix[pivot] = matrix[pivot], matrix[j]
        for i in range(j+1, degree):
            for h in range(degree, j-1, -1):
                value = matrix[j][j]*matrix[i][h] - matrix[i][j]*matrix[j][h]
                assert value % denom == 0
                matrix[i][h] = value // denom
        denom = matrix[j][j]
    out = [0]*degree
    for j in reversed(range(degree)):
        v = matrix[j][-1] - sum(matrix[j][i]*out[i] for i in range(j+1, degree))
        assert v % matrix[j][j] == 0
        out[j] = v // matrix[j][j]
    assert remainder(multiply(step, out), phi) == target
    return out


def desired(p, retained):
    squares = {i*i % p for i in range(1, p)}
    chi = [0] + [1 if i in squares else -1 for i in range(1, p)]
    a = [v + chi[i-1] for i, v in enumerate(chi)]
    return remainder(scale(a, p if retained else 1), [1]*p)


def check(mask, extra):
    n, k, lower = 2312, 6, 2
    primes = (5, 7, 11)
    kept = [p for i, p in enumerate(primes) if mask & (1 << i)]
    omitted = [p for p in primes if p not in kept]
    modulus = prod(p*p for p in kept) * extra
    assert omitted and all(modulus % p for p in omitted)
    factors = [1, 1]
    for p in primes:
        factors = multiply(factors, [1]*p)
    grid = multiply(y_power(k), factors)
    sn = remainder([1]*n, grid)
    h = multiply(y_power(k), [1, 1])
    target = add(sn, scale(remainder(sn, h), -1))
    assert all(v % 2 == 0 for v in add(target, scale(sn, -1)))

    z = add(power_x(modulus, grid), [-1])
    g = [1, 1]
    for p in kept + omitted:
        y = y_power(k) if p in kept else multiply(y_power(lower-1), z)
        step = scale(multiply(g, y), 2)
        delta = add(desired(p, p in kept), scale(remainder(target, [1]*p), -1))
        v = integral_quotient(step, p, delta)
        target = remainder(add(target, multiply(v, step)), grid)
        g = multiply(g, [1]*p)
    assert g == factors

    spacing = 2*modulus*sum(factors)
    for j in range(lower, k):
        step = scale(multiply(y_power(j-1), multiply(z, factors)), 2)
        step = remainder(step, grid)
        assert jet(step, j) == spacing
        value = jet(target, j)
        offset = -(abs(value) // spacing) * ((value > 0) - (value < 0))
        if j == lower and value % spacing == 0:
            offset += 1
        target = add(target, scale(step, offset))
        assert abs(jet(target, j)) <= spacing

    assert all(v % 2 == 0 for v in add(target, scale(sn, -1)))
    assert not remainder(target, [1, 1])[0]
    for p in primes:
        assert remainder(target, [1]*p) == desired(p, p in kept)
    t = [jet(target, i) for i in range(k)]
    assert not any(t[:lower]) and t[lower]
    # Divide directly by (1+Y)^modulus - 1 up to degree k-1.
    for i in range(1, k):
        assert t[i] % modulus == 0
        v = t[i] // modulus
        for j in range(i, k):
            t[j] -= v*comb(modulus, j-i+1)
    assert not any(t)


if __name__ == "__main__":
    assert __debug__
    trials = 0
    for mask in range(7):
        for extra in (1, 3, 2**8*13, 2**104*17):
            check(mask, extra)
            trials += 1
    print("integral releases", trials, "all seven proper subsets, four extra moduli each")
