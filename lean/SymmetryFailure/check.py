"""Independent arithmetic and small finite tests. Python 3.11+, standard library."""
from hashlib import sha256
from itertools import combinations, permutations, product
from math import comb, factorial, gcd, lcm, prod


def check(ok, claim):
    if not ok:
        raise ValueError(claim)


def select(a, mass):
    return a * (29 * ((3 * mass) // (58 * a) + 1) + 18)


def first_size():
    t = 8
    s = 135488 * t
    k = 28 * s + 4
    q = factorial(511) // 29**17
    check(q == prod(i // gcd(i, 29) for i in range(1, 512)), "stripped product")
    check(gcd(q, 29) == 1 and all(29 * q % i == 0 for i in range(1, 512)), "periods")
    z = (q * factorial(28))**28
    check(z % 29 == 1 and all(z % (q*i) == 0 for i in range(1, 29)), "enlargement")
    a = z << (28*t)
    mass = 29**(s+1)
    n = select(a, mass)
    check(k == 30349316 and (1 << (28*t)) > k, "order")
    check(1000*a < mass and a % 29 == 1 and n % a == 0 and n % 29 == 18, "congruences")
    check(3*mass < 2*n <= 3*mass + 94*a and 3*n < 5*mass, "window")
    check(4*mass <= 3*(n - k*(29*z - 1)), "box width")
    check(k*z + 29 <= n, "parity reduction")
    check(2**(657000*t) <= n <= 2**(700000*t), "scale")
    check(2**(650000*t+1) < mass // 29**8, "integer collapse")
    check(29*q + ((29*q*k) << (651000*t)) <= 2**(656000*t), "last stride")
    for m, r, log in [(8192, t//8, 106496), (512, 29*t, 4608), (29, 9344*t, 103)]:
        check(comb(m, 2)*r+4 >= k and (m == 8192 or comb(m, 2)*r+4 == k), "orders")
        check(factorial(m) <= 1 << log, "factorial bound")
    check(106496*(t//8)+4 <= 14000*t and 4608*29*t+4 < 313000*t-1, "operator budgets")
    check(103*9344*t+4 <= (650000+313000)*t, "final operator")
    check(4*k*(k+1)*700000*t < 1 << (100*t), "energy")
    # Cross-check the shorter dyadic spacing and both ends of a progression.
    d = (k.bit_length()+27)//28
    step = z << (28*d)
    first = select(step, mass)
    size = mass//(300*step) + 1
    last = first + 29*step*(size-1)
    check(d <= t and k < 2**(28*d) <= k*2**28, "minimal exponent")
    check(3*mass < 2*first and 3*last < 5*mass and first % 29 == last % 29 == 18, "progression")
    check(mass <= 300*z*2**50*t*size, "frequency")
    print("First family member: t", t, "s", s, "k", k, "length bits", n.bit_length())
    raw = n.to_bytes((n.bit_length()+7)//8, "big")
    print("SHA-256 of length (unsigned shortest big-endian)", sha256(raw).hexdigest())
    print("Lower-frequency progression: d", d, "cardinality bits", size.bit_length())


def shorter_size():
    b = lcm(*range(1, 162))
    a = (b//29)*4096
    q = (3*29**59 + 2*a-1)//(2*a)
    n = next(a*i for i in range(q, q+29) if a*i % 29 == 18)
    check(n == 286796029879408133156588396987420710120602205436581193369040039197931714059928993792000,
          "first admissible length under the shorter rule")
    check(b < 2**227 and gcd(b//29, 29) == 1 and 2**287 < n < 2**288, "short scales")
    check(3*n < 5*29**59 and 4*29**59 <= 3*(n-1628*(b-1)), "short room")
    ex = [(1628*(166-i)+6900)//13695 for i in range(1, 166)]
    check(sum(ex) == 1628 and sum(i*v for i, v in enumerate(ex, 1)) == 90645, "exponents")
    print("Shorter length arithmetic only:", n)


def profiles():
    full = frozenset(range(18))
    alive = [frozenset(x) for x in combinations(range(18), 9)]
    sizes = [len(alive)]
    for j in range(1, 5):
        alive = [a for a in alive if sum(i**j*(1 if i in a else -1) for i in full) % 29 == 0]
        sizes.append(len(alive))
        if j == 3:
            chosen = alive
    a = frozenset([0, 1, 2, 3, 6, 8, 13, 14, 15])
    rev = frozenset(17-i for i in a)
    orbit = {a, rev, full-a, full-rev}
    check(len(orbit) == 4 and set(chosen) == orbit and alive == [], "profile table")
    for pat in chosen:
        check(frozenset(17-i for i in pat) != pat, "asymmetry")
        v = [int(i in pat) - int(i in full-pat) for i in range(29)]
        for s in range(5):
            # Invert the cyclic first difference. Intermediate preimages must
            # have sum zero, so their additive constant is forced.
            x = [w * 29**s for w in v]
            for j in range(28*s+4):
                check(sum(x) == 0, "cyclic solvability")
                y = [0]
                for i in range(1, 29):
                    y.append(y[-1] - x[i])
                check([y[i-1]-y[i] for i in range(29)] == x, "cyclic inversion")
                mean, r = divmod(sum(y), 29)
                check((r != 0) == (j == 28*s+3), "sharp obstruction")
                x = [v0-mean for v0 in y]
    z = [int(i in a) - int(i in full-a) for i in range(32)]
    for i, c in enumerate([19, -28, 10]):
        z[i] -= c
        z[i+29] += c
    check(all(sum(v*i**d for i,v in enumerate(z)) == 0 for d in range(4)), "lift")
    print("Balanced profiles and successive power tests:", *sizes)
    print("Four signed reversals, exact cyclic depths for s = 0 through 4, corrected lift passed.")


def operators():
    # Compare the signed sum in the determinant with direct multiplication.
    for m in range(2, 9):
        x = [1]
        for j in range(1, m):
            for d in range(1, j+1):
                y = [0]*(len(x)+d)
                for i, v in enumerate(x):
                    y[i] -= v
                    y[i+d] += v
                x = y
        y = [0]*len(x)
        shift = comb(m, 3)
        for perm in permutations(range(m)):
            parity = sum(v > w for j, v in enumerate(perm) for w in perm[j+1:])
            y[sum(i*j for i, j in enumerate(perm)) - shift] += (-1)**parity
        check(x == y and sum(map(abs, x)) <= factorial(m), "determinant identity")
    # Integer, degree-six data on residue classes, sampled through actual shifts.
    for L in (1, 2, 5):
        b = 29*L

        def h(i):
            q, r = divmod(i, b)
            return sum((((3*r*r+7)*(j+1)+r) % 31-15)*comb(q, j) for j in range(7))

        for s in (8, 9, 12):
            k = 28*s+4
            row = [(-1)**(k-j)*comb(k, j) for j in range(k+1)]
            for a in range(0, b, L):
                check(sum((-1)**(7-i)*comb(7, i)*h(a+b*i) for i in range(8)) == 0,
                      "degree bound")
                value = sum(v*h(a+L*i) for i,v in enumerate(row))
                check(value % 29**(s-7) == 0, "29-power descent")
    print("Vandermonde factors through size 8 and 261 integer shift tests passed.")


def fourier():
    # Fourier inversion for four columns (1,i) and means z_i/2.
    # Work in Z[Y]/(Y^32+1), Y a primitive 64th root. Weights have
    # a common denominator 4^4, omitted on both sides.
    z = (1, -1, 0, 1)
    total = [0]*32
    for a, b in product(range(64), repeat=2):
        terms = {0: 1}
        for i, w in enumerate(z):
            update = {}
            for e, value in terms.items():
                for sign in (-1, 1):
                    q, r = divmod(e+sign*(a+b*i), 32)
                    update[r] = update.get(r, 0) + (-1)**(q % 2)*value*(2+sign*w)
            terms = update
        for e, value in terms.items():
            total[e] += value
    words = [x for x in product((-1, 1), repeat=4) if not sum(x) and
             not sum(i*v for i, v in enumerate(x))]
    weight = sum(prod(2+u*v for u,v in zip(z, x)) for x in words)
    check(len(words) == 2 and total == [weight*64**2]+[0]*31, "exact Fourier sum")
    print("Exact four-column inversion: 4096 modes, weight", weight, "of 256.")


if __name__ == "__main__":
    first_size()
    shorter_size()
    profiles()
    operators()
    fourier()
    print("All checks passed.")
