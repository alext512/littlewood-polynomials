"""Part C. Reserve sites at length 4 * 13**30, with ordinary moments through two."""

from collections import Counter

L = [1, -1, -1, 1, -1, 1, 1, -1, -1, 1, 1, -1]
d = len(L) - 1
q = 13
powers = [q**i for i in range(31)]
last = powers[-1]
n = 4*last
copies = 21


def rank_test():
    width = 144
    pivots = {}
    count = 0
    for b in range(1, d + 2):
        for j in range(width - b*d):
            count += 1
            row = [0]*width
            row[j:j+b*d+1:b] = L
            for i in range(width):
                if row[i] % 101 == 0:
                    continue
                if i not in pivots:
                    inv = pow(row[i], -1, 101)
                    pivots[i] = [x*inv % 101 for x in row]
                    break
                a = row[i]
                for h in range(i, width):
                    row[h] = (row[h] - a*pivots[i][h]) % 101
    rank = len(pivots)
    assert rank == width - 3
    print("degree", d, "rows", count, "rank mod 101", rank, "codimension", width-rank)


def moments(x):
    return (1, x, (-1)**(x % 2), x*(x-1)//2)


def adjust(col, sign, row):
    for i, x in enumerate(row):
        col[i] += sign*x


def make_reserve():
    N = 32*(d+1)**6
    M = q*N + 1
    C = M + 2*d*d + 2*d
    J = 2*d*C*M*n.bit_length()
    assert n >= 16*d*d*(J + 1)
    used, control = set(), {}
    extra = stride = 0
    for p in powers:
        for i in range(3):
            site = i*p
            block = site - site % 4
            direction = 1 if block < n//2 else -1
            partial = [[0]*4]
            for t in range(2*copies):
                while True:
                    stride += 1
                    step = direction*4*stride
                    positions = [(block + step*h, -L[h]) for h in range(1, d+1) if L[h]]
                    if all(j not in used for j, _ in positions):
                        break
                for j, _ in positions:
                    assert 0 <= j <= n - 4 and j not in used and j % 4 == 0
                    used.add(j)
                for track in range(4):
                    col = [0]*4
                    for j, sign in positions:
                        adjust(col, sign, moments(j+track))
                    assert tuple(col[:3]) == moments(block+track)[:3]
                    if track == site % 4:
                        w = partial[-1].copy()
                        adjust(w, 1, col)
                        partial.append(w)
                    else:
                        # The unused tracks cancel in the first three coordinates.
                        extra += col[3] if t < copies else -col[3]
            control[p, i] = partial
    print("length", n, "reserved sites", 4*len(used), "stride trials", stride)
    return used, control, extra


def exterior_moments(blocks):
    # Before flips, each +--+ block contributes (0, 0, 0, 2) at any block start.
    return [0, 0, 0, 2*blocks]


def test():
    # Compare the bulk formula with literal sums on adjacent and separated blocks.
    direct = [0]*4
    assert direct == exterior_moments(0)
    for blocks, start in enumerate((0, 4, n-4), 1):
        for j, sign in enumerate((1, -1, -1, 1)):
            adjust(direct, sign, moments(start+j))
        assert direct == exterior_moments(blocks)

    used, control, extra = make_reserve()
    low = high = count = 0
    for t in range(48):
        col = exterior_moments(last-len(used))
        col[3] += extra
        coeff = Counter()
        changed = set()
        for z in range(t % 3 + 1):
            j = (n-1)*((37*t + 173*z + 7919) % 9823)//9823
            if z == 0 and t < 2:
                j = t*(n-1)
            while j-j%4 in used:
                j += 4
            assert 0 <= j < n and j not in changed
            changed.add(j)
            sign = 1 if j % 4 in (0, 3) else -1
            adjust(col, -2*sign, moments(j))
            b, x = j % 2, j
            for p in powers[:-1]:
                h = p*q
                y = b*h + 2*h*((j+h-b*h)//(2*h))
                step, r = divmod(x-y, 2*p)
                assert r == 0 and abs(step) <= 6
                x = y
                coeff[p, 2] += sign*step
                coeff[p, 0] -= sign*step
            m, r = divmod(x-b*last, 2*last)
            assert r == 0 and abs(m) <= 2
            coeff[last, b] += sign
            coeff[last, 2] += sign*m
            coeff[last, 0] -= sign*m
        for anchor, partial in control.items():
            value = coeff[anchor]
            low, high = min(low, value), max(high, value)
            assert abs(value) <= copies
            adjust(col, 2, partial[copies+value])
            adjust(col, -1, partial[2*copies])
        assert col[:3] == [0, 0, 0]
        count += int(col[3] != 0)
    print("48 complete sign checks at G after 1, 2 or 3 exterior flips")
    print("coefficient range", low, high)
    print("exact ordinary order two", count)
    assert count == 48


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    rank_test()
    test()
