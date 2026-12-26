"""Part D. Exact division of Taylor series and binary grade translations."""
from math import comb


def mul(a, b, k):
    out = [0] * k
    for i, v in enumerate(a[:k]):
        for j, t in enumerate(b[:k-i]):
            out[i+j] += v * t
    return out


def product(chains, width):
    result = [1]
    for p, powers in chains:
        for i, multiplicity in enumerate(powers):
            row = [sum(comb(t * p ** i, j) for t in range(p)) for j in range(width)]
            for _ in range(multiplicity):
                result = mul(result, row, width)
    return result


def extract(modulus, chains, k):
    w = k - 1
    u = [comb(modulus, j + 1) for j in range(w)]
    z = product(chains, w)
    q = []
    for j in range(w):
        v = u[j] - sum(q[i] * z[j-i] for i in range(j))
        coeff, frac = divmod(v, z[0])
        if frac:
            return f"fraction at {j}"
        if coeff % 2:
            return f"odd at {j}"
        q.append(coeff)
    assert mul(z, q, w) == u
    return "pass"


def modulus(chains, k):
    length = k + sum(t << i for p, powers in chains if p == 2
                     for i, t in enumerate(powers))
    a = length.bit_length()
    odd = 1
    for p, powers in chains:
        b = sum(powers)
        e = b + 1 + (k - 2) // (p - 1) if b > 1 else b
        if p == 2:
            a = max(a, e)
        else:
            odd *= p ** e
    return odd << a


def division():
    count = simple = 0
    for k in (3, 4, 7, 8, 11, 16, 24, 37, 48, 67):
        for dyadic in ([], [1], [2, 1], [4, 2, 1]):
            for ternary in ([], [1], [2], [3, 1], [3, 2, 1]):
                chains = [(2, dyadic), (3, ternary), (5, [2, 1]), (7, [1]), (11, [1])]
                for c in (1, 38):
                    assert extract(c * modulus(chains, k), chains, k) == "pass"
                    count += 1
                    simple += len(dyadic) < 2
    print("quotients", count, "including no repeated dyadic factor", simple)
    fail = extract(3 ** 2 * 2 ** 10, [(3, [2])], 8)
    assert fail == "fraction at 2"
    print("k=8 square at 3 with v3(M)=2:", fail)
    fail = extract(8, [(2, [1])], 8)
    assert fail == "odd at 6"
    print("k=8 simple at 2 with M=8:", fail)


def binary_mul(a, b):
    value = 0
    while b:
        if b & 1:
            value ^= a
        b >>= 1
        a <<= 1
    return value


def binary_power(a, n):
    value = 1
    for _ in range(n):
        value = binary_mul(value, a)
    return value


def remainder(a, b):
    while a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length() - b.bit_length())
    return a


def translate():
    # Binary polynomials are stored by bit, with constant term at bit zero.
    valid = bad = 0
    for k in range(3, 25):
        n = k * 16
        m = 1 + k // 3
        odd = binary_mul(binary_mul(binary_power(7, m), 73), 31)
        z = binary_mul(binary_power(3, k+m+2), odd)
        d = 45 << (k+m+2).bit_length()
        for step in (d, 2*d, 3*d, d//3):
            delta = ((1 << (n + 2*step)) - 1) ^ (((1 << n) - 1) << step)
            if step == d//3:
                bad += int(bool(remainder(delta, z)))
            else:
                assert remainder(delta, z) == 0
                valid += 1
    assert (valid, bad) == (66, 21)
    print("grade transfers", valid, "failures when deleting a ternary digit", bad)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    division()
    translate()
