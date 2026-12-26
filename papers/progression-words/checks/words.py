"""Exact controls for Part A. Run with Python 3.11, with assertions enabled."""
from math import factorial
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import partition as pw

if not __debug__:
    sys.exit("Run without -O so that all tests are enabled.")


def pattern(data):
    return {"base": data[0],
            "flips": [j for j, value in enumerate(data) if value != data[0]]}


def runs(data):
    pieces = []
    for j, value in enumerate(data):
        if not j or value != data[j - 1]:
            pieces.append([j, 1, 1, value])
        else:
            pieces[-1][2] += 1
    return pieces


def direct(data, d):
    return [sum(x * i**h for i, x in enumerate(data)) for h in range(d)]


def raw(data):
    return {"raw": "".join("+" if x == 1 else "-" for x in data)}


def fails(call, *args):
    try:
        call(*args)
    except ValueError:
        return 1
    raise AssertionError("invalid input accepted")


def small():
    cases = pairs = 0
    for n in range(1, 11):
        for mask in range(1 << n):
            f = [1 if (mask >> j) & 1 else -1 for j in range(n)]
            step = min(n, 1 + mask % 4)
            rows = []
            for a in range(step):
                g = f[a::step]
                rows.append([a, step if len(g) > 1 else 1, len(g),
                             pattern(g) if a % 2 else runs(g)])
            for sigma in (-1, None, 1):
                w = f + [t * sigma for t in reversed(f)] if sigma else f
                z = pw.moments(len(w), 6, {"rows": rows}, sigma)
                assert z == direct(w, 6)
                cases += 1
    triples = [(a, b, m) for a in range(8)
               for b in range(1, 9) for m in range(1, 5)]
    sites = {(a, b, m): set(range(a, a + m * b, b)) for a, b, m in triples}
    for x in triples:
        for y in triples:
            assert pw.clash(x, y) == bool(sites[x] & sites[y])
            pairs += 1

    bad = [
        [[0, 1, 4, {"base": 1, "flips": [1, 1]}]],
        [[0, 1, 4, [[0, 2, 2, 1], [1, 1, 2, -1]]]],
        [[0, 1, 3, [[0, 1, 3, 1]]]],
        [[0, 1, 4, [[0, 1, 4, 2]]]],
        [[0, 2, 3, {"base": -1, "flips": []}],
         [1, 1, 1, {"base": 1, "flips": []}]],
    ]
    rejected = sum(fails(pw.moments, 4, 2, {"rows": rows}) for rows in bad)
    assert (cases, pairs, rejected) == (6138, 65536, 5)
    print("small moment comparisons", cases, "intersection tests", pairs,
          "rejected corruptions", rejected)


def additional():
    odd = neither = changed = 0
    for n in range(1, 11):
        d = min(5, (2 * n - 1).bit_length()**2)
        for mask in range(1 << n):
            f = [1 if (mask >> j) & 1 else -1 for j in range(n)]
            site = [[j, v] for j, v in enumerate(f)]
            y = direct([(v + 1) // 2 for v in f], d)
            query = {"n": n, "targets": y, "pins": site}
            split = [j for j in range(n) if f[j] == f[-1-j]]
            unsplit = [j for j in range(n) if f[j] != f[-1-j]]
            if split and unsplit:
                rows = [[0, 1, n, raw(f)]]
                cert = {"rows": rows, "pairs": [split[0], unsplit[0]]}
                q = dict(query, reflection="neither")
                assert pw.verify(q, cert) == direct(f, d)
                neither += 1
                changed += fails(pw.verify, q, dict(cert, pairs=cert["pairs"][::-1]))
            if n % 2 and f == f[::-1]:
                half = [[0, 1, n // 2, runs(f[:n//2])]] if n > 1 else []
                cert = {"rows": half, "middle": f[n//2]}
                q = dict(query, reflection=1)
                assert pw.verify(q, cert) == direct(f, d)
                odd += 1
                changed += fails(pw.verify, q, dict(cert, middle=-cert["middle"]))
                changed += fails(pw.verify, dict(q, reflection=-1), cert)
            cert = {"rows": [[0, 1, n, pattern(f)]]}
            assert pw.verify(query, cert) == direct(f, d)
            changed += fails(pw.verify, dict(query, targets=y[:-1] + [y[-1] + 1]), cert)
            changed += fails(pw.verify, dict(query, pins=[[0, -f[0]]]), cert)
    print("odd folded words", odd, "words with neither reflection", neither,
          "rejected changes", changed)


def equipow():
    # dreeves/equipow, index.html at 7ec277260385f30a83ff0ac95dcc1291d4dc7f1e.
    # The first half is encoded from the most significant bit. See [5].
    cases = [
        (12, 81846085739877120,
         "B0CBC94F1E2C68D1E3A6371C357C4B1347952BB968236CF6C82CD9CE01F3"),
        (13, 204917990870930220576,
         "94E71B4AB0A5E5785A33AC2F58C2778C2D699A17D467584AD5B4297A4EB48D2BCAD2B3C5255AE612A567"),
    ]
    for k, t, code in cases:
        half = [1 if b == "1" else -1 for b in bin(int(code, 16))[2:].zfill(4 * len(code))]
        n = len(half) * 2
        q = {"n": n, "order": k, "exact": True, "reflection": (-1)**k}
        cert = {"rows": [[0, 1, len(half), pattern(half)]]}
        z = pw.verify(q, cert)
        full = half + [q["reflection"] * v for v in reversed(half)]
        assert z == direct(full, k + 1) == [0] * k + [t * factorial(k)]
        assert fails(pw.verify, dict(q, order=k + 1, exact=False), cert)
        print("exact order", k, "length", n, "leading Taylor coefficient", t)


def repeated():
    m = 10**90 + 71
    rows = [[i, 128, m, [[0, 1, m, (-1)**i.bit_count()]]] for i in range(128)]
    z = pw.verify({"n": 128 * m, "order": 7, "exact": True}, {"rows": rows})
    assert z == [0] * 7 + [-5040 * (2**21) * m]
    print("exact order 7 at length", 128 * m, "rows", len(rows))


if __name__ == "__main__":
    small()
    equipow()
    repeated()
    additional()
