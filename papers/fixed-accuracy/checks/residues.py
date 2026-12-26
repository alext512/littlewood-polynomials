"""Compare the residue joins of Part D with unsplit polynomial arithmetic."""
from math import comb

if not __debug__:
    raise SystemExit("Run with assertions enabled.")


def choose(n, i):
    return comb(n, i) if n >= 0 else (-1)**i * comb(i-1-n, i)


def shift(a, denominator, exponent, copies, step):
    """Multiply by (1-X)^exponent modulo 1+X^step+...+X^((copies-1)step)."""
    size = step*(copies-1)
    assert len(a) == size
    for _ in range(max(exponent, 0)):
        last = a[-1]
        a = [a[0]] + [x-y for x, y in zip(a[1:], a)]
        for i in range(0, size, step):
            a[i] += last
    for _ in range(max(-exponent, 0)):
        # Subtract a multiple of the modulus to vanish at one. Then divide.
        total = sum(a)
        a = [copies*x for x in a]
        denominator *= copies
        for i in range(0, size, step):
            a[i] -= total
        for i in range(1, size):
            a[i] += a[i-1]
    return a, denominator


def integral(a, den):
    if any(x % den for x in a):
        return None
    return [x//den for x in a]


def taylor(a, degree, modulus):
    return [sum(x*comb(i, j) for i, x in enumerate(a)) * (-1)**j % modulus
            for j in range(degree)]


def mul(a, b, cutoff):
    ans = [0]*min(len(a)+len(b)-1, cutoff)
    for i, x in enumerate(a):
        if x and i < cutoff:
            for j, y in enumerate(b[:cutoff-i]):
                ans[i+j] += x*y
    return ans


def join(children, p, d, gamma, s):
    r = (p-1)*d
    width = (p+2)*r
    var = [0]+[(-1)**(j+1)*comb(p, j) for j in range(1, p+1)]
    f = var[1:]
    f[-1] -= 1
    f = integral(f, p)
    # Construct the cleared prefactor v^(r+gamma) (1+U F)^(-s).
    factor = [0]*width
    power = [1]
    for j in range(d):
        scale = choose(-s, j)*p**j
        start = r+gamma-(p-1)*j
        for i, x in enumerate(power):
            factor[start+i] += scale*x
        power = mul(power, f, width)
    expression = [0]*width
    for j, child in enumerate(children):
        part = [0]
        for x in reversed(child):
            part = mul(part, var, width)
            part[0] += x
        term = mul(part, [(-1)**i*comb(j, i) for i in range(j+1)], width)
        for i, x in enumerate(term):
            expression[i] += x
    v = [x % p**d for x in mul(factor, expression, width)]
    if any(v[:p*r]):
        return None
    return v[p*r:]


def recursive(a, den, exponent, p, d, b, M, events):
    levels = {}
    c = M
    r = (p-1)*d
    while c:
        step = b*M//c
        # Independently check the coefficient condition of D (6) at each cut.
        for j in range(1, (p+3)*r):
            assert sum(comb(i*step, j) for i in range(p**d)) % p**d == 0
        parents = {}
        for i in range(c):
            if c == M:
                values = integral(*shift(a[i::M], den, r+exponent//M, p**d, b))
                if values is None:
                    return False
                row = taylor(values, 2*r, p**d)
            else:
                quotient = exponent//(p*c)
                gamma = exponent//c - p*quotient
                assert 0 <= gamma < p
                s = r+quotient
                children = [levels[i+j*c] for j in range(p)]
                row = join(children, p, d, gamma, s)
                events[0] += 1
                events[1] += int(s < 0)
                if row is None:
                    return False
            parents[i] = row
        levels = parents
        c //= p
    return not any(levels[0][:r])


def run():
    events = [0, 0]
    accepted = rejected = fractional = 0
    # Finite examples use the checked Taylor condition directly.
    for p, d, b, M in [(2, 1, 16, 8), (2, 2, 64, 8), (2, 3, 64, 4),
                       (3, 1, 81, 9), (3, 2, 81, 9), (5, 1, 125, 5)]:
        copies = p**d
        step = b*M
        n = step*(copies-1)
        seed = [((3*j*j+7*j+5) % 17)-8 for j in range(n)]
        for exponent in [-M*((p-1)*d+1)-1, -M+1, -1, 0, 1, M+2]:
            a, den = shift(seed, 1, -exponent, copies, step)
            changed = a[:]
            changed[0] += 1
            cases = [(a, den), (changed, den), (seed, p)]
            for index, (poly, scale) in enumerate(cases):
                x = integral(*shift(poly, scale, exponent, copies, step))
                result = recursive(poly, scale, exponent, p, d, b, M, events)
                assert result == (x is not None)
                if index == 0:
                    assert x == seed
                if result and integral(poly, scale) is None:
                    fractional += 1
                accepted += int(result)
                rejected += int(not result)
    assert min(accepted, rejected, fractional, events[1]) > 0
    print("agreements, passes, failures, passes with fractional input:",
          accepted+rejected, accepted, rejected, fractional)
    print("joins, joins with negative s:", *events)


if __name__ == "__main__":
    run()
