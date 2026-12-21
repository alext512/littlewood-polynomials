"""An indexed high-order sign seed and the exterior correction.

Python 3.11+, standard library only. Indices start at zero. Ascending digit
order means least significant first. Neither iteration over the word nor a
search over permutations is part of an index query.
"""
from functools import lru_cache
from math import comb, factorial


def parameters(k):
    if k < 1:
        raise ValueError("positive order required")
    d = 3
    while comb(d, 2) <= k+1:
        d += 1
    return d, (2*d)**d


def base_digits(y, radix, size):
    out = []
    for _ in range(size):
        y, a = divmod(y, radix)
        out.append(a)
    if y:
        raise ValueError("out of range")
    return tuple(out)


def integer(y, q):
    out = 0
    for a in reversed(y):
        out = out*q+a
    return out


def rank(y):
    # Stable, zero-based.
    return tuple(sum((v, j) < (u, i) for j, v in enumerate(y))
                 for i, u in enumerate(y))


def parity(y):
    return (-1)**sum(x > z for i, x in enumerate(y) for z in y[i+1:])


def kernel(k, d):
    """Order exactly k+1, constant 1, degree below d^3."""
    q = [1]
    for j in range(1, d-1):
        m = d-1-j
        if j == 1:
            m += k+1-comb(d-1, 2)
        for _ in range(m):
            q = [a-b for a, b in zip(q+[0]*j, [0]*j+q, strict=True)]
    assert len(q)-1 < d**3 and sum(map(abs,q)) <= (2*d)**d
    return tuple(q)


def mul2(a, b):
    # Multiplication in F2[X] using bit fields.
    out = 0
    while b:
        low = b & -b
        out ^= a << (low.bit_length()-1)
        b -= low
    return out


def reduce2(a, b):
    while a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length()-b.bit_length())
    return a


def xpower2(n, poly):
    v = 1
    for b in bin(n)[2:]:
        v = reduce2(mul2(v, v) << int(b), poly)
    return v


class Seed:
    """Sign word of order k+1. No input word needed."""

    def __init__(self, k):
        self.k = k
        d, self.E = parameters(k)
        self.d = d
        self.R = kernel(k, d)
        self.T = factorial(d) << (d**3).bit_length()
        self.P = sum((x & 1) << i for i, x in enumerate(self.R))
        self.D = D = 7*d+3
        self.H = H = (D+2)*d**3+d
        self.q = 1+(D+1)*(D*d**3+1)*(H+1)
        self.F = self.T*self.q**D
        assert self.F <= self.E**82
        # x^T=1 mod (X+1)*R is exactly the required binary divisibility.
        assert xpower2(self.T, self.P ^ (self.P << 1)) == 1

    @lru_cache(maxsize=256)
    def odd(self, j):
        if not 0 <= j < self.T:
            raise IndexError(j)
        # Quotient of U_T by R modulo two. For this one output, obtain
        # only bits j, ..., j-deg R by a shifted series numerator.
        Q = self.P ^ (self.P << 1)
        r = len(self.R)-1
        L = max(0, j-r)
        inv_x = Q >> 1
        z = 1
        for bit in bin(L)[2:]:
            z = mul2(z, z)
            if bit == '1':
                z = mul2(z, inv_x)
            z = reduce2(z, Q)
        out = 0
        for t in range(L, j+1):
            if z & 1:
                out += self.R[j-t]
                z ^= Q
            z >>= 1
        assert out % 2 and abs(out) <= self.E
        return out

    def gapped(self, y):
        v = sorted(y)
        return (v[0],) + tuple(b-a for a,b in zip(v,v[1:])) + (self.q-1-v[-1],)

    def good(self, y):
        # The chosen positions stay the same under the orbit action.
        return tuple(j for j, v in enumerate(y) if y.count(v)==1)[:self.d]

    def encode(self, y, copy, pi):
        """One target for a bad source, copy number and permutation."""
        d, D, H = self.d, self.D, self.H
        g = self.gapped(y)
        bank = g.index(max(g))
        s = sum((v-i)**2 for i, v in enumerate(pi))
        assert 0 <= copy < self.E
        packet = [s, (bank+1)*s]
        packet += [d*s+v-i for i, v in enumerate(pi)]
        packet += [(v+1)*s for v in rank(y[:d])]
        packet += [(v+1)*s for v in base_digits(copy, 2*d, d)]
        t = 0
        delta = [0]*(D+1)
        for j in range(1, D):
            if not g[j]:
                delta[j] = packet[t] if t < len(packet) else s
                t += 1
            elif j != bank:
                delta[j] = s*(H+1)
        assert t >= len(packet)
        delta[bank] = -sum(delta)
        assert g[bank]+delta[bank] > H
        v, x = [], 0
        for a,b in zip(g[:-1], delta[:-1]):
            x += a+b
            v.append(x)
        return tuple(v[i] for i in rank(y))

    def decode(self, y, copies):
        """Recover the one possible addressed point in a good orbit."""
        d, D, H = self.d, self.D, self.H
        if not copies or len(set(y)) != D:
            return None
        g = self.gapped(y)
        small = [v for v in g[1:-1] if v <= H]
        if len(small) < 3*d+2:
            return None
        s, marker = small[:2]
        if not 0 < s <= d**3 or marker % s:
            return None
        bank = marker//s-1
        if not 0 <= bank <= D or g[bank] <= H:
            return None
        pi = tuple(v-d*s+i for i,v in enumerate(small[2:2+d]))
        if sorted(pi) != list(range(d)) or not matches_cost(pi, s):
            return None
        rest = small[2+d:2+3*d]
        if any(v % s for v in rest):
            return None
        a = tuple(v//s-1 for v in rest[:d])
        c = tuple(v//s-1 for v in rest[d:])
        if sorted(a) != list(range(d)) or not all(0 <= v < 2*d for v in c):
            return None
        copy = integer(c, 2*d)
        if copy >= copies:
            return None
        # This is the only possible target arrangement of this orbit.
        initial = sorted(y[:d])
        target = tuple(initial[i] for i in a)+y[d:]
        undo = [0]*(D+1)
        for j in range(1, D):
            if j != bank:
                undo[j] = g[j] if g[j] <= H else s*(H+1)
        undo[bank] = -sum(undo)
        orig = [x-v for x,v in zip(g,undo)]
        if min(orig)<0 or orig.index(max(orig))!=bank:
            return None
        v, x = [], 0
        for a0 in orig[:-1]:
            x += a0
            v.append(x)
        src = tuple(v[i] for i in rank(target))
        if len(self.good(src))==d or self.encode(src, copy, pi)!=target:
            return None
        return src, copy, pi, target

    def value(self, j, y):
        a = self.odd(j)
        sg = 1 if a > 0 else -1
        positions = self.good(y)
        if len(positions) < self.d:
            return sg
        relative = parity(tuple(y[i] for i in positions))
        hit = self.decode(y, (abs(a)-1)//2)
        if hit is None:
            return relative
        _, _, pi, target = hit
        baseline = sg * parity(pi) * parity(target[:self.d]) * relative
        return -baseline if target == y else baseline

    def __call__(self, index):
        if not 0 <= index < self.F:
            raise IndexError(index)
        u, j = divmod(index, self.T)
        return self.value(j, base_digits(u, self.q, self.D))


def matches_cost(pi, s):
    return sum((i-v)**2 for i, v in enumerate(pi)) == s


class Wrap:
    """Center and two exterior zones. Query bits without expanding the word."""

    def __init__(self, seed, T, odd, copies, n, asymmetric=False):
        self.seed, self.T, self.odd, self.copies = seed, T, odd, copies
        F = seed.F
        B = T//2
        # b = a*(F*t-1) exterior block coordinate, before subtracting 1.
        self.tiles = (F-1)*copies
        self.used = F*B*self.tiles
        self.n, self.asymmetric = n, asymmetric
        if T % 2 or (n-T) % (2*F) or (n-T)//2 < self.used+F:
            raise ValueError("length or tiling budget")

    def __call__(self, index):
        if not 0 <= index < self.n:
            raise IndexError(index)
        right = index >= self.n//2
        factor = 1 if right or self.seed.k%2==0 else -1
        j = index-self.n//2 if right else self.n//2-1-index
        B, F = self.T//2, self.seed.F
        if j < B:
            return factor * (1 if self.odd(B+j)>0 else -1)
        pos = j-B
        if pos >= self.used:
            if self.asymmetric and not right and pos < self.used+F:
                factor = -factor
            return factor*self.seed((pos-self.used)%F)
        row, offset = divmod(pos, B)
        tile, slot = divmod(row, F)
        # Reverse the seed. Several targets can occur in the same tile.
        a = F-1-slot
        m = self.odd(B+offset)
        factor *= 1 if m>0 else -1
        if a and (tile+1)%a==0 and (tile+1)//a <= (abs(m)-1)//2:
            factor = -factor
        return factor*self.seed(a)
