"""Part B. Exact digit cuts and one scaled disjoint progression construction."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import partition as pw

if not __debug__:
    sys.exit("Run without -O so that all tests are enabled.")


def ceildiv(x, y):
    return -(-x // y)


def reverse(i, base, digits):
    total = 0
    for _ in range(digits):
        i, rem = divmod(i, base)
        total = base * total + rem
    return total


def scale(n, base):
    digits, cells = 0, 1
    while cells <= n:
        digits += 1
        cells *= base
    return digits, cells


def cuts(n, p, left, right, den):
    """Cover the half-open interval of reversed digits by residue classes."""
    digits, cells = scale(n, p)
    a, b = ceildiv(left * cells, den), ceildiv(right * cells, den)
    out = []

    def take(lo, width, residue, stride):
        if lo >= b or lo + width <= a:
            return
        if a <= lo and lo + width <= b:
            out.append((residue, stride))
            return
        assert width > 1
        for i in range(p):
            take(lo + i * (width // p), width // p, residue + stride * i, stride * p)

    take(0, cells, 0, 1)
    assert len(out) <= 2 * p * (digits + 1)
    return out


def examples():
    cases = seen = worst = 0
    for p in (3, 5, 7):
        for n in (35, 246, 811):
            t, u = scale(n, p)
            rho = [reverse(i, p, t) for i in range(n)]
            for lo, hi in [(1, 16), (0, 21), (3, 9), (17, 21), (12, 12), (0, 11)]:
                residues = cuts(n, p, lo, hi, 21)
                f = [sum(i % step == a for a, step in residues) for i in range(n)]
                assert f == [int(u * lo <= 21 * r < u * hi) for r in rho]
                seen += n
                for a in range(1, 21):
                    if a % p:
                        for i in range(a):
                            error = 0
                            for j in range(i, n, a):
                                error += 21 * f[j] - (hi - lo)
                                assert abs(error) <= 21 * (2 * p * (t + 1) + 2)
                                worst = max(worst, abs(error))
                            cases += 1
    assert (seen, cases, worst) == (19656, 8928, 103)
    print("digital membership", seen, "progressions, all prefixes", cases,
          "peak numerator /21", worst)
    # Coprimality is necessary. A step of five stays on one label in base five.
    assert cuts(1000, 5, 0, 1, 5) == [(0, 5)]
    print("stride five in base five, residue zero error", 200 - 40)


def scaled():
    """Balance both parities and the first moment at G=(1-X)(1-X^2)."""
    p, t, size = 5, 34, 96
    n = 4 * p**t
    anchors = [0, 1] + [2 * p**j for j in range(t + 1)]
    used, offsets = set(), []
    trials = radius = 0
    for point in anchors:
        start = point - point % 4
        b = 4 * size
        while True:
            trials += 1
            slots = [start + 4 * (h * b + i) for h in (1, 2, 3)
                     for i in range(2 * size * h)]
            if used.isdisjoint(slots):
                break
            b += 2 * size
        assert len(set(slots)) == len(slots) and max(slots) + 3 < n
        used.update(slots)
        radius = max(radius, 12 * (b + 2 * size))
        offsets.append(b)

    windows = []
    for point in anchors:
        start = point - point % 4
        if windows and windows[-1][1] >= start:
            windows[-1][1] = start + radius
        else:
            windows.append([start, start + radius])
    assert windows[-1][1] < n

    total = [0] * 5
    rows = 0

    def add(a, step, m, sign):
        nonlocal rows
        if not m:
            return
        assert m > 0 and step > 0 and 0 <= a <= a + (m - 1) * step < n
        assert sign in (1, -1)
        count, first, second = pw.powers(a, step, m, 3)
        assert count == m and (second - first) % 2 == 0
        odd = (m + a % 2) // 2 if step % 2 else (a % 2) * m
        values = [m - odd, odd, first, (second - first) // 2]
        for j, v in enumerate(values):
            total[j] += sign * v
        total[4] += m
        rows += 1

    # Exterior signs. Powers of five give nested moduli, so a common
    # position would give equal residues in the smaller modulus.
    labels = [(a, b, (-1)**s) for s in (0, 1)
              for a, b in cuts(n, p, s, s + 1, 2)]
    for j, (a, b, _) in enumerate(labels):
        for c, e, _ in labels[:j]:
            assert (c - a) % min(b, e)

    def exterior(lo, hi):
        old = total[4]
        for a, b, sign in labels:
            first = lo + (a - lo) % b
            if first < hi:
                add(first, b, ceildiv(hi - first, b), sign)
        assert total[4] - old == hi - lo

    last = 0
    for lo, hi in windows:
        exterior(last, lo)
        last = hi
    exterior(last, n)
    pre = total.copy()

    # Find the balanced base-five corrections, including the two parities.
    assert (pre[1] - pre[2]) % 4 == pre[0] % 2 == pre[1] % 2 == 0
    w = (pre[1] - pre[2]) // 4
    corr = [-pre[0] // 2, -pre[1] // 2]
    for j in range(2, len(anchors)):
        a = w if j + 1 == len(anchors) else (w + 2) % p - 2
        w = (w - a) // p
        corr[0] -= a
        corr.append(a)
    assert w == 0

    # Each occupied four-site block is assigned once. At each offset
    # within the block the two signs use complementary index intervals.
    occupied = set()
    for point, b, change in zip(anchors, offsets, corr, strict=True):
        assert -size <= change <= size
        for h in (1, 2, 3):
            start = point - point % 4 + 4 * h * b
            for i in range(2 * size):
                pos = start + 4 * h * i
                assert pos not in occupied and pos % 4 == 0
                assert any(lo <= pos and pos + 4 <= hi for lo, hi in windows)
                occupied.add(pos)
            for r in range(4):
                m = size + (change if point % 4 == r else 0)
                sign = -1 if h == 3 else 1
                add(start + r, 4 * h, m, sign)
                add(start + r + 4 * h * m, 4 * h, 2 * size - m, -sign)

    def fill(a, end):
        assert a <= end and (end - a) % 4 == 0
        for r, sign in enumerate((1, -1, -1, 1)):
            add(a + r, 4, (end - a) // 4, sign)

    occ = sorted(occupied)
    index = 0
    for lo, hi in windows:
        a = lo
        while index < len(occ) and occ[index] < hi:
            fill(a, occ[index])
            a = occ[index] + 4
            index += 1
        fill(a, hi)
    assert index == len(occ)
    assert total == [0, 0, 0, -54597485025486188388930606587867562968350698259790, n]
    assert (len(windows), trials, len(anchors), rows) == (29, 185, 37, 60465)
    print("length", n, "windows", len(windows), "placement trials", trials,
          "anchors", len(anchors))
    print("exterior even odd first", *pre[:3], "correction range", min(corr), max(corr))
    print("disjoint progressions", rows, "even odd first second-Taylor covered", *total)


if __name__ == "__main__":
    examples()
    scaled()
