"""Direct integer checks for progression witnesses, Littlewood polynomials XVI.

Run with no arguments for examples or with REQUEST.json WORD.json to verify.
The two inputs are separate. A success concerns exactly the supplied request.

Request: {"n": 4, "order": 2, "exact": true, "reflection": 1, "pins": [[2,-1]]}
Word:    {"rows": [[0,1,2,{"raw":"+-"}]]}

Use an integer "order" (at least, unless "exact" is true) or a nonempty
"targets" array of subset power sums, beginning at degree zero. Optional
"reflection" is 1, -1 or "neither". Optional "pins" are [position, sign]
pairs. Signs are integers 1 or -1. All indices start at zero.

An outer row is [start, step, count, payload]. A payload is a partition
in local indices by rows [start, step, count, sign], or a dictionary
{"base": 1, "flips": [1, 2]} with strictly increasing local exceptions,
or {"raw": "+--+"}. Use step 1 on singletons. Under reflection supply the
first half only, plus "middle" for odd length. For "neither", use all
positions and supply "pairs": [i,j] giving a mirror agreement at i and
disagreement at j.

Use reasonable input sizes. This code checks decoded data. It does not
enforce the asymptotic work budget or supply a resource-bounded JSON parser.
"""

from json import loads
from math import comb, gcd
from pathlib import Path
import sys


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def integer(x):
    return type(x) is int


def sign(x):
    require(integer(x) and abs(x) == 1, "invalid sign")
    return x


def clash(row, other):
    """Intersection of finite progressions, including the endpoint tests."""
    a, b, m = row[:3]
    c, e, r = other[:3]
    lo = max(a, c)
    hi = min(a + b * (m - 1), c + e * (r - 1))
    g = gcd(b, e)
    if lo > hi or (c - a) % g:
        return False
    q = e // g
    t = ((c - a) // g * pow(b // g, -1, q)) % q if q > 1 else 0
    return lo + (a + b * t - lo) % (b * q) <= hi


def partition(n, rows):
    require(type(rows) is list, "expected row list")
    total = 0
    for i, row in enumerate(rows):
        require(type(row) is list and len(row) == 4, "row format")
        a, b, m = row[:3]
        require(all(map(integer, (a, b, m))), "noninteger progression")
        require(a >= 0 and b >= 1 and m >= 1 and a + b * (m - 1) < n,
                "invalid progression bounds")
        require(m > 1 or b == 1, "use unit step for a singleton")
        for j in range(i):
            require(not clash(row, rows[j]), "overlap")
        total += m
    require(total == n, "incomplete partition")


def powers(a, b, m, d):
    """Unweighted sums for h = 0 through d-1 by Part A (1)."""
    sums = []
    for h in range(d):
        v = (a + b * m)**(h + 1) - a**(h + 1)
        v -= sum(comb(h + 1, j) * b**(h + 1 - j) * sums[j] for j in range(h))
        u, r = divmod(v, (h + 1) * b)
        require(not r, "nonintegral power sum")
        sums.append(u)
    return sums


def independent(n, rows, d):
    """Validate all data on n independent sites. Return signed moments."""
    partition(n, rows)
    result = [0] * d

    def add(a, b, m, weight):
        if m == 1:
            for h in range(d):
                result[h] += weight * a**h
        else:
            for h, s in enumerate(powers(a, b, m, d)):
                result[h] += weight * s

    for a, b, m, data in rows:
        if type(data) is list:
            partition(m, data)
            for c, e, r, value in data:
                add(a + b * c, b * e, r, sign(value))
        elif type(data) is dict and data.keys() == {"base", "flips"}:
            base = sign(data["base"])
            flips = data["flips"]
            require(type(flips) is list, "expected flips list")
            add(a, b, m, base)
            last = -1
            for j in flips:
                require(integer(j) and last < j < m, "invalid flip index")
                last = j
                add(a + b * j, 1, 1, -2 * base)
        elif type(data) is dict and data.keys() == {"raw"}:
            raw = data["raw"]
            require(type(raw) is str and len(raw) == m, "raw length")
            for j, char in enumerate(raw):
                require(char in "+-", "raw sign")
                add(a + b * j, 1, 1, 1 if char == "+" else -1)
        else:
            raise ValueError("unknown payload")
    return result


def locate(rows, i):
    for a, b, m, value in rows:
        j, rem = divmod(i - a, b)
        if rem == 0 and 0 <= j < m:
            return j, value
    raise ValueError("site outside partition")


def read_site(rows, i):
    j, data = locate(rows, i)
    if type(data) is list:
        return locate(data, j)[1]
    if "raw" in data:
        return 1 if data["raw"][j] == "+" else -1
    return -data["base"] if j in data["flips"] else data["base"]


def moments(n, d, word, reflection=None, pins=None):
    """Read the whole signed moment vector, including implicit mates."""
    require(integer(n) and n >= 1 and integer(d) and d >= 1, "dimension")
    both = reflection == "neither"
    folded = reflection is not None and not both
    if folded:
        sign(reflection)
        require(n % 2 == 0 or reflection == 1, "negative reflection at center")
    keys = {"rows"}
    if both:
        keys.add("pairs")
    if folded and n % 2:
        keys.add("middle")
    require(type(word) is dict and word.keys() == keys, "word format")
    rows = word["rows"]
    sums = independent(n // 2 if folded else n, rows, d)
    if folded:
        sums = [
            sums[h] + reflection * sum(
                comb(h, t) * (n - 1)**(h - t) * (-1)**t * sums[t]
                for t in range(h + 1)
            ) for h in range(d)
        ]
        if n % 2:
            mid = sign(word["middle"])
            sums = [v + mid * (n // 2)**h for h, v in enumerate(sums)]

    def at(i):
        require(integer(i) and 0 <= i < n, "invalid site")
        if not folded or i < n // 2:
            return read_site(rows, i)
        if i == n - 1 - i:
            return word["middle"]
        return reflection * read_site(rows, n - 1 - i)

    if both:
        pair = word["pairs"]
        require(type(pair) is list and len(pair) == 2, "mirror witnesses")
        i, j = pair
        require(at(i) == at(n - 1 - i), "missing agreement")
        require(at(j) != at(n - 1 - j), "missing disagreement")
    if pins is not None:
        require(type(pins) is list, "expected pins list")
        for pin in pins:
            require(type(pin) is list and len(pin) == 2, "pin format")
            require(at(pin[0]) == sign(pin[1]), "wrong prescribed sign")
    return sums


def verify(request, word):
    require(type(request) is dict, "request format")
    n = request.get("n")
    require(integer(n) and n >= 1, "length")
    subset = "targets" in request
    keys = {"n", "pins", "reflection"} | (
        {"targets"} if subset else {"order", "exact"})
    require(request.keys() <= keys and None not in request.values(),
            "unexpected request field or null")
    if subset:
        y = request["targets"]
        L = (2 * n - 1).bit_length()
        require(type(y) is list and 1 <= len(y) <= L**2
                and all(map(integer, y)), "invalid subset targets")
        d = len(y)
    else:
        k = request.get("order")
        exact = request.get("exact", False)
        require(integer(k) and 1 <= k < n and type(exact) is bool,
                "order out of range or invalid exact flag")
        d = k + int(exact)
    sums = moments(n, d, word, request.get("reflection"), request.get("pins"))
    if subset:
        whole = powers(0, 1, n, d)
        require(all(sums[j] == 2 * y[j] - whole[j] for j in range(d)),
                "wrong subset moments")
    else:
        require(not any(sums[:k]), "order too small")
        require(not exact or sums[k] != 0, "order too large")
    return sums


def examples():
    request = {"n": 4, "order": 2, "exact": True,
               "reflection": 1, "pins": [[2, -1]]}
    print("folded +--+ signed moments", verify(request, {"rows": [
        [0, 1, 2, {"raw": "+-"}]
    ]}))
    variants = [
        [[0, 1, 4, {"base": 1, "flips": [1, 2]}]],
        [[0, 3, 2, {"raw": "++"}], [1, 1, 2, {"raw": "--"}]],
        [[0, 1, 4, [[0, 3, 2, 1], [1, 1, 2, -1]]]],
    ]
    for rows in variants:
        v = verify({"n": 4, "targets": [2, 3, 9]}, {"rows": rows})
        require(v == [0, 0, 4], "example")
    print("three full partitions checked against subset targets", [2, 3, 9])


def no_duplicates(items):
    obj = dict(items)
    require(len(obj) == len(items), "duplicate key")
    return obj


def read_json(path):
    return loads(Path(path).read_text(encoding="utf-8"),
                 object_pairs_hook=no_duplicates)


if __name__ == "__main__":
    if len(sys.argv) == 1:
        examples()
    elif len(sys.argv) == 3:
        try:
            result = verify(read_json(sys.argv[1]), read_json(sys.argv[2]))
            print("verified signed moments", result)
        except (ValueError, OSError) as exc:
            sys.exit("rejected or unreadable input: " + str(exc))
    else:
        sys.exit("usage: partition.py [REQUEST.json WORD.json]")
