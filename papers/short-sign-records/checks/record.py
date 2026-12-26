"""Check a finite sign record and compute residue power sums.

See the guide for the record format, size convention and examples.
Run without arguments for small checks, or with --help for the interface.
"""

from functools import lru_cache
from math import gcd, lcm, comb, prod
from pathlib import Path
import json, sys


def require(cond):
    if not cond:
        raise ValueError("record constraint")


def pos(x):
    return type(x) is int and x > 0


def bit(x):
    return type(x) is int and abs(x) == 1


def integers(x):
    return type(x) is list and all(type(z) is int for z in x)


def ap_touch(A, B):
    x, h, u, _ = A
    y, d, v, _ = B
    lo = max(x, y)
    hi = min(x + (u - 1) * h, y + (v - 1) * d)
    if lo > hi:
        return False
    g = gcd(h, d)
    if (y - x) % g:
        return False
    a = x + h * ((y - x) // g * pow(h // g, -1, d // g) % (d // g))
    return lo + (a - lo) % lcm(h, d) <= hi


def validate(D):
    require(type(D) is dict and set(D) == {"n", "grade", "cells", "pins", "pairs"})
    n = D["n"]
    g = D["grade"]
    pins = D["pins"]
    require(pos(n) and type(g) is int and g in (-1, 0, 1) and not (g and n % 2))
    stop = n // 2 if g else n
    require(type(pins) is list and len(pins) <= 4)
    for pin in pins:
        require(integers(pin) and len(pin) == 2 and 0 <= pin[0] < stop and bit(pin[1]))
    require(len({x for x, v in pins}) == len(pins))
    right = 0
    require(type(D["cells"]) is list)
    for cell in D["cells"]:
        require(type(cell) is list and len(cell) == 5)
        l, h, mode, q, u = cell
        require(
            type(l) is int
            and l == right
            and pos(h)
            and l < h <= stop
            and integers(q)
            and type(u) is list
        )
        right = h
        if mode == "P":
            require(q and all(bit(x) for x in q))
            a = []
            for item in u:
                require(integers(item) and len(item) == 4)
                start, stride, c, v = item
                require(
                    pos(stride)
                    and pos(c)
                    and bit(v)
                    and l <= start
                    and start + stride * (c - 1) < h
                )
                a.append(item)
            # Interval filter first, then exact compatibility of any overlapping stride ranges.
            old = []
            for item in sorted(a):
                old = [w for w in old if w[0] + (w[2] - 1) * w[1] >= item[0]]
                for w in old:
                    require(not ap_touch(item, w))
                old.append(item)
        else:
            require(mode == "U" and all(x > 1 for x in q))
            R = prod(q)
            require(all(gcd(x, R // x) == 1 for x in q))
            largest = sum(R - R // x for x in q)
            end = 0
            for b, e, c, t, w in u:
                require(
                    type(b) is int
                    and pos(e)
                    and b >= end
                    and e > b
                    and l <= b * R
                    and (e - 1) * R + largest < h
                )
                require(type(c) is int and bit(t) and type(w) is list and len(w) == len(q))
                for x, y in zip(w, q):
                    require(integers(x) and len(x) == y)
                end = e
    require(right == stop)
    pairs = D["pairs"]
    if pairs is not None:
        require(not g and integers(pairs) and len(pairs) == 2)
        for x, v in zip(pairs, (1, -1)):
            require(0 <= x < n and entry(D, x) * entry(D, n - 1 - x) == v)


def local(D, i, pinned=True):
    if pinned:
        for x, v in D["pins"]:
            if i == x:
                return v
    for l, h, mode, q, u in D["cells"]:
        if not l <= i < h:
            continue
        if mode == "P":
            for start, stride, c, v in u:
                if start <= i < start + c * stride and (i - start) % stride == 0:
                    return v
            return q[i % len(q)]
        R = prod(q)
        y = sum((R // x) * ((i * pow(R // x, -1, x)) % x) for x in q)
        j = (i - y) // R
        for b, e, c, t, w in u:
            if b <= j < e:
                v = c + sum(z[i % len(z)] for z in w)
                return 1 if v > 0 else -1 if v < 0 else t
        return 1
    raise ValueError("missing site")


def entry(D, i):
    g = D["grade"]
    n = D["n"]
    require(type(i) is int and 0 <= i < n)
    return g * local(D, n - 1 - i) if g and i >= n // 2 else local(D, i)


class Sum:
    """Map X^i to (i mod s, [1,i,...,i^k]); product by binomial addition."""

    def __init__(self, k, s):
        require(pos(s) and type(k) is int and k >= 0)
        self.s = s
        self.k = k
        self.binom = [[comb(r, j) for j in range(r + 1)] for r in range(k + 1)]
        self.zero = (0,) * (k + 1)

    def mon(self, i):
        return {i % self.s: tuple(i**j for j in range(self.k + 1))}

    def add(self, U, V, c=1):
        for i, b in V.items():
            U[i] = tuple(x + c * y for x, y in zip(U.get(i, self.zero), b))

    def mul(self, U, V):
        W = {}
        for i, a in U.items():
            for j, b in V.items():
                k = (i + j) % self.s
                z = W.get(k, self.zero)
                W[k] = tuple(
                    z[r] + sum(c * a[v] * b[r - v] for v, c in enumerate(row))
                    for r, row in enumerate(self.binom)
                )
        return W

    @lru_cache(maxsize=4096)
    def powers(self, n):
        # sum of j^r for j=0..n-1 from telescoping (j+1)^(r+1)-j^(r+1)
        a = []
        for r in range(self.k + 1):
            t = n ** (r + 1) - sum(comb(r + 1, j) * z for j, z in enumerate(a))
            u, v = divmod(t, r + 1)
            require(not v)
            a.append(u)
        return tuple(a)

    def ap(self, x, d, m, pattern=(1,)):
        # whole periods plus the last part, cached by phase, stride and size
        start = x % lcm(len(pattern), self.s)
        a = self.pattern(start, d, m, tuple(pattern))
        return self.mul(self.mon(x - start), a)

    @lru_cache(maxsize=1024)
    def pattern(self, x, d, m, pattern):
        n = lcm(len(pattern), self.s)
        b = n // gcd(d, n)
        v = d * b
        T = {}
        for j in range(min(m, b)):
            p = x + d * j
            h = (m - j - 1) // b + 1
            r = p % self.s
            sg = pattern[p % len(pattern)]
            z = self.powers(h)
            w = tuple(
                sg * sum(c * p ** (l - a) * v**a * z[a] for a, c in enumerate(row))
                for l, row in enumerate(self.binom)
            )
            self.add(T, {r: w})
        return T

    def totals(self, D):
        out = {}
        for l, h, mode, q, u in D["cells"]:
            if mode == "P":
                self.add(out, self.ap(l, 1, h - l, q))
                for x, d, m, v in u:
                    self.add(out, self.ap(x, d, m, q), -1)
                    self.add(out, self.ap(x, d, m), v)
            else:
                self.add(out, self.ap(l, 1, h - l))
                R = prod(q)
                for b, e, c, t, w in u:
                    vals = {c: self.mon(0)}
                    for x, weights in zip(q, w):
                        a = R // x
                        perm = pow(a, -1, x)
                        y = {}
                        for i, j in enumerate(weights):
                            sh = self.mon(a * ((i * perm) % x))
                            for k, z in vals.items():
                                self.add(y.setdefault(k + j, {}), self.mul(sh, z))
                        vals = y
                    neg = {}
                    for score, z in vals.items():
                        if score < 0 or (not score and t < 0):
                            self.add(neg, z)
                    self.add(out, self.mul(neg, self.ap(b * R, R, e - b)), -2)
        for i, v in D["pins"]:
            self.add(out, self.mon(i), v - local(D, i, False))
        if D["grade"]:
            rev = {
                (-r) % self.s: tuple((-1) ** j * z for j, z in enumerate(t))
                for r, t in out.items()
            }
            self.add(out, self.mul(rev, self.mon(D["n"] - 1)), D["grade"])
        return tuple(out.get(i, self.zero) for i in range(self.s))


def check(D, k, s=1):
    validate(D)
    U = Sum(k, s).totals(D)
    v = tuple(map(sum, zip(*U)))
    require(v[-1] != 0 and not any(v[:-1]))
    return U


def check_request(D, length, order, symmetry="any", modulus=1):
    """Match the requested word as well as its complete power sums."""
    require(pos(length) and type(order) is int and order >= 0)
    require(symmetry in ("any", "prescribed", "neither"))
    require(type(D) is dict and D.get("n") == length)
    sums = check(D, order, modulus)
    if symmetry == "prescribed":
        require(D["grade"] == (-1) ** order)
    if symmetry == "neither":
        require(D["grade"] == 0 and D["pairs"] is not None)
    return sums


def example():
    return {
        "n": 12,
        "grade": 0,
        "cells": [[0, 12, "P", [1, -1, -1, 1], [[8, 3, 2, -1], [9, 1, 2, 1]]]],
        "pins": [],
        "pairs": [4, 0],
    }


def self_test():
    plain = example()
    symmetric = {
        "n": 4,
        "grade": 1,
        "cells": [[0, 2, "P", [1, -1], []]],
        "pins": [],
        "pairs": None,
    }
    antisymmetric = {
        "n": 2,
        "grade": -1,
        "cells": [[0, 1, "P", [1], []]],
        "pins": [],
        "pairs": None,
    }
    assert check_request(plain, 12, 2, "neither") == ((0, 0, 4),)
    assert check_request(symmetric, 4, 2, "prescribed") == ((0, 0, 4),)
    assert check_request(antisymmetric, 2, 1, "prescribed") == ((0, -1),)
    for record in (plain, symmetric, antisymmetric):
        for s in (1, 2, 3, 5, 8, 11):
            n = record["n"]
            k = 1 if n == 2 else 2
            sums = check_request(record, n, k, "any", s)
            assert sums == tuple(
                tuple(sum(entry(record, i) * i**j for i in range(a, n, s)) for j in range(k + 1))
                for a in range(s)
            )
    failures = [
        (plain, 8, 2, "any"),
        (plain, 12, 1, "any"),
        (plain, 12, 3, "any"),
        (plain, 12, 2, "prescribed"),
        (symmetric, 4, 2, "neither"),
        (dict(plain, pairs=None), 12, 2, "neither"),
        (dict(plain, pairs=[0, 4]), 12, 2, "neither"),
        (dict(plain, grade=True), 12, 2, "any"),
        (plain, 12, 2, "unknown"),
        (dict(plain, pins=[[2, 1]]), 12, 2, "any"),
    ]
    for request in failures:
        try:
            check_request(*request)
        except ValueError:
            continue
        raise AssertionError("incorrect request accepted")
    print("Three exact words, 18 comparisons and", len(failures), "rejected requests.")
    print("Example:", json.dumps(plain, separators=(",", ":")))


def unique_object(items):
    result = dict(items)
    require(len(result) == len(items))
    return result


def main():
    if len(sys.argv) == 1:
        if not __debug__:
            raise SystemExit("Run the examples with assertions enabled.")
        self_test()
        return
    import argparse

    parser = argparse.ArgumentParser(
        description="Check a sign record against a length and an exact order at one."
    )
    parser.add_argument("file", type=Path)
    parser.add_argument("length", type=int)
    parser.add_argument("order", type=int)
    parser.add_argument("--symmetry", choices=("any", "prescribed", "neither"), default="any")
    parser.add_argument("--modulus", type=int, default=1)
    parser.add_argument("--index", type=int, help="Also return the sign at a zero-based index.")
    args = parser.parse_args()
    try:
        record = json.loads(args.file.read_bytes(), object_pairs_hook=unique_object)
        sums = check_request(record, args.length, args.order, args.symmetry, args.modulus)
        if args.index is not None:
            value = entry(record, args.index)
    except (OSError, ValueError, TypeError, KeyError, IndexError) as error:
        raise SystemExit(f"Record or request rejected ({error}).") from None
    print("Length", args.length, "exact order", args.order, "symmetry request", args.symmetry)
    print("Residue power sums", sums)
    if args.index is not None:
        print("Index", args.index, "sign", value)


if __name__ == "__main__":
    main()
