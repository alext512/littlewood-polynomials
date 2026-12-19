"""Small integer certificates for the companion to Paper III. Python 3.11+.

Check the cyclic lift and the symmetry action without constructing a sign
word. Check the constants of the separate family using exponents and a
modular evaluation of the length formula. Only standard Python is needed.
"""
from math import comb, factorial, gcd, lcm, prod
import sys

if not __debug__:
    sys.exit("Run with assertions enabled")

p = 29
C = {0, 1, 2, 3, 6, 8, 13, 14, 15}
D = {0, 1, 5, 6, 7, 8, 10, 12, 13}
active = set(range(18))


def profile(A):
    return [2*int(i in A)-int(i in active) for i in range(p)]


def difference(v, step, k, binary=False):
    """Multiply by (X^step - 1)^k in the cycle of length 29."""
    step %= p
    for _ in range(k):
        v = [v[i-step]-v[i] for i in range(p)]
        if binary:
            v = [c % 2 for c in v]
    return v


def integrate(y, step):
    """One primitive of a balanced cycle. Fix the zeroth position at zero."""
    assert not sum(y) and gcd(step, p) == 1
    v = [0]*p
    for j in range(1, p):
        i = j*step % p
        v[i] = v[(i-step) % p]-y[i]
    return v


def geometric(m, step=1):
    """J_m(X^step) reduced modulo both X^29 - 1 and 2."""
    assert gcd(step, p) == 1
    q, r = divmod(m, p)
    v = [0]*p
    for i in range(p):
        v[i*step % p] = (q + (i < r)) % 2
    return v


def convolution(u, v):
    return [sum(c*v[i-j] for j, c in enumerate(u)) % 2 for i in range(p)]


def lift():
    """Theorem 1. Compute the cyclic quotient and its parity adjustment in §11."""
    s = 58
    k = 28*s+4
    L = lcm(*range(1, 162))//p
    A = 4096*L
    # Round up first, then move in multiples of A to residue 18.
    q = (3*p**(s+1)+2*A-1)//(2*A)
    n = A * (q + (18*pow(A, -1, p)-q) % p)
    assert n == 286796029879408133156588396987420710120602205436581193369040039197931714059928993792000
    assert k*L+p <= n
    # J_n / (X^L-1)^k in characteristic two reduces to the cyclic
    # convolution below, using J_4096(Y) = (Y-1)^4095 in that field.
    t1 = convolution(difference(geometric(L), L, 4095-k, True),
                     geometric(n//A, A))
    assert difference(t1, L, k, True) == geometric(n)
    for S in (C, D, active-C, active-D):
        m = [p**s*z for z in profile(S)]
        assert [x % 2 for x in m] == geometric(n)
        v = m
        for j in range(k):
            v = integrate(v, L)
            if j < k-1:
                a, r = divmod(sum(v), p)
                assert r == 0
                v = [x-a for x in v]
        # Subtract a multiple of J_29 to get the same cyclic parities
        # as any integral lift of the characteristic-two quotient.
        shift = (v[0]-t1[0]) % 2
        t0 = [x-shift for x in v]
        assert [x % 2 for x in t0] == t1
        assert difference(t0, L, k) == m
    print("Cyclic lifts at order 1628: four exact products and parity adjustments")


def orbit():
    assert {17-i for i in C} == active-D
    sets = {frozenset(S) for S in (C, D, active-C, active-D)}
    assert len(sets) == 4
    for S in sets:
        R = {17-i for i in S}
        assert {frozenset(T) for T in (S, R, active-S, active-R)} == sets
    z = profile(C) + [0]*3
    for j, value in enumerate((19, -28, 10)):
        z[j] -= value
        z[j+p] += value
    assert all(sum(comb(i, j)*x for i, x in enumerate(z)) == 0 for j in range(4))
    print("Profile bijections and the four zero Taylor coefficients in §17")


def scales():
    # Theorem 2, independent of the order-1628 calculation.
    S = 135488
    K = 28*S
    def h(m):
        return m*(m-1)//2

    assert 8*K <= h(8192) and K == 29*h(512) == 9344*h(29)
    assert 13*8192 == 106496 and 106496//8 + 4 <= 14000
    assert 9*512*29 == 133632 and 133632+4 < 313000
    assert factorial(29) < 2**103 and 103*9344 == 962432
    assert 962432+4-313000 <= 650000
    assert sum(i*(29-i) for i in range(1, 29)) == 4060
    assert 2**97 <= p**20 and 657000 <= 97*6774 and 20*6774 <= S-7
    assert 5*(S+1)+1 <= 700000
    assert K+5 < 2**22 and 700000 < 2**20
    # Use t <= 2^t, hence k+1 <= 2^(23t) and 700000t <= 2^(21t).
    assert 23*2+21 == 67 and 2+67 <= 100
    assert 8192*h(8192)//8+4 < 2**99
    assert 2*327000+100 == 654100 and 654100+100 < 655000
    assert 655000+100+2 < 657000 and 327000-14000 == 313000
    assert 650000+1 < 651000 and K+4+7 < 7*651000
    assert 4060*9344+4 < 2**26
    assert 651000+23+5+4608+2 < 657000
    assert 67+7 <= 657000 and 24+72 <= 128 and 2*7**6 < 8**6
    L = prod(i//p if i % p == 0 else i for i in range(1, 512))
    Z = (L*factorial(28))**28
    assert all(p*L % i == 0 for i in range(1, 512))
    assert all(Z % (L*i) == 0 for i in range(1, p))
    assert L < 2**4608 and Z < 2**133000 and Z % p == 1
    assert 133000+28+10 < 657000 and pow(2, 28, p) == 1
    print("Family: period bit lengths", L.bit_length(), Z.bit_length())
    # If r = 3N mod 58A then 2n = 3N-r+94A. Evaluate the first member
    # modulo 58A. No expansion of N, n or the frequency modulus.
    t = 8
    s, k = S*t, K*t+4
    A = Z * 2**(28*t)
    modulus = 58*A
    three_N = 3*pow(p, s+1, 2*modulus) % (2*modulus)
    r = three_N % modulus
    gap = 94*A-r
    residue = (three_N+gap)//2 % modulus
    assert (three_N+gap) % 2 == 0 and residue % A == 0 and residue % p == 18
    assert 36*A < gap <= 94*A and k == 30349316
    print("First family member: order", k, "length mod 29", residue % 29)


if __name__ == "__main__":
    lift()
    orbit()
    scales()
