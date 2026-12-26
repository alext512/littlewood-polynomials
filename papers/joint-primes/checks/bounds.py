"""Integer comparisons and exhaustive check for the two finite lower bounds."""

from itertools import product
from math import prod


def check():
    base = prod((128, 9, 5, 7, 11, 13, 17))
    assert base == 98_017_920
    factors = ((3, 9), (5, 5), (7, 7), (11, 11), (13, 13), (17, 17))
    for k, upper in [(111, 11 * base), (113, 19 * base)]:
        for prime, q in factors:
            phi = q - q // prime
            assert (upper**2 + q**2)**phi < phi**phi * prime**(2*k)
        print(f"order {k}, six norm comparisons below {upper}")

    assert base % 19 == 17 and (9 * base + 18) // 19 < 19**6
    n = 10 * base
    assert (n % 19, n % 23) == (18, 22)
    assert (n + 18) // 19 < 2 * 19**6
    assert all(9 * (abs(1 + b) + abs(-1 + b)) + abs(b) <= 19
               for b in (-1, 0, 1))
    demand = 18 * 19**6 + 22 * 23**5
    capacity = 437 * ((n + 436) // 437)
    assert demand == 988_425_404 > capacity == 980_179_201
    print(f"joint demand {demand}, capacity at most {capacity}")

    total = 0
    for j in range(11, 19):
        h = j * base % 19
        assert h == 38 - 2*j
        assert (j * base + 18) // 19 < 2 * 19**6
        powers = [[pow(x, i, 19) for x in range(h)] for i in range(5)]
        count = 0
        for tail in product((-1, 1), repeat=h - 1):
            row = (1,) + tail
            assert any(sum(c * t for c, t in zip(row, f)) % 19 for f in powers)
            count += 1
        assert count == 2**(h-1)
        total += count
        print(f"width {h}, checked {count} rows up to negation, no survivors")
    assert total == 43_690
    print(f"{total} rows in all")


if __name__ == "__main__":
    assert __debug__
    check()
