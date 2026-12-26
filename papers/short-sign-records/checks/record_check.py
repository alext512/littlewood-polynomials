"""Literal and compressed word comparisons using the standalone verifier."""

import sys, math, random, json, hashlib
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent.resolve()))
import record


def naive(data, k, s):
    seq = [record.entry(data, i) for i in range(data["n"])]
    return tuple(
        tuple(sum(seq[i] * i**j for i in range(r, len(seq), s)) for j in range(k + 1))
        for r in range(s)
    )


def small():
    rng = random.Random(92173)
    comp = 0
    bad = 0
    for Q in ([], [3], [4, 3], [8, 9, 5], [5, 7, 9]):
        z = math.prod(Q)
        weights = [[rng.randrange(-5, 6) for i in range(q)] for q in Q]
        stop = z * 21
        end = stop + 800
        vals = [[0, 4, 0, -1, weights], [5, 8, -2, 1, weights], [8, 14, 2, -1, weights]]
        ap = [[stop, 4, 125, 1], [stop + 3, 6, 101, -1], [stop + 723, 12, 4, 1]]
        cells = [[0, stop, "U", Q, vals], [stop, end, "P", [-1, 1, 1, -1, -1], ap]]
        for grade in (0, -1, 1):
            d = dict(
                n=end * (2 if grade else 1),
                cells=cells,
                pins=[[5, 1], [6, -1], [stop + 2, 1]],
                pairs=None,
                grade=grade,
            )
            record.validate(d)
            for s, k in ((1, 9), (3, 3), (8, 4), (12, 2), (17, 1)):
                assert record.Sum(k, s).totals(d) == naive(d, k, s)
                comp += 1
        for mode in range(7):
            t = json.loads(json.dumps(d))
            if mode == 0:
                t["cells"][0][1] += 1
            if mode == 1:
                t["cells"][1][4][1][0] = stop + 2
            if mode == 2:
                t["cells"][0][4][0][1] = 6
            if mode == 3:
                t["cells"][0][4][2][1] = 25
            if mode == 4:
                t["pins"][-1][1] = 0
            if mode == 5:
                t["cells"][0][3] = [6, 10]
            if mode == 6:
                t["cells"][1][3][1] = -2
            try:
                record.validate(t)
            except ValueError:
                bad += 1
            else:
                raise AssertionError(mode)
    print("full comparisons", comp, "rejected malformed", bad)


def big():
    from sparse_check import example

    for e in (19, 29):
        d = example(e, True)
        msg = json.dumps(d, separators=(",", ":")).encode()
        print("exponent", e, "bytes", len(msg), "digest", hashlib.sha256(msg).hexdigest())
        t = record.check(json.loads(msg), 2, 6)
        S = sum(r[-1] for r in t)
        assert S == (96 if e == 19 else 72)
        print("CRT", tuple(r[0] for r in t), "ordinary", tuple(map(sum, zip(*t))))
        d["grade"] = 1
        d["n"] *= 2
        d["pairs"] = None
        u = record.check(d, 2, 1)
        assert u == ((0, 0, 2 * S),)
        d["pins"].append([0, -record.entry(d, 0)])
        try:
            record.check(d, 2, 1)
        except ValueError:
            print("paired", u, "one changed pair rejected")
        else:
            raise AssertionError("changed pair passed")


if __name__ == "__main__":
    small()
    big()
