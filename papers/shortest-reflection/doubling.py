"""Integer and rational checks for the 2,187 orders in Theorem 1.
Use Python 3.11 or later with assertions enabled. No sign enumeration.
"""
from fractions import Fraction as Q
from math import isqrt, prod, factorial, ceil

m, q, u = 3**7, 3**8, 38587
k, T = 2*m*u, 2**28
H = k+m-2
B, D = 3**u, 3**(u+6)
P = 2**18
limits = (42409, 139, 23, 7, 5, 3, 3)


def prime(p):
    return p >= 2 and all(p % i for i in range(2, isqrt(p)+1))


def length():
    odds = [p for p in range(3, max(limits)+1, 2) if prime(p)]
    return T * prod(p for z in limits for p in odds if p <= z)


def log_bound(x):
    """Bounds by the first 16 terms, then a geometric upper bound."""
    def series(y):
        z = (y-1)/(y+1)
        assert 0 <= z <= Q(1, 3)
        lower = 2*sum(z**i/i for i in range(1, 32, 2))
        return lower, lower + 2*z**33/(33*(1-z*z))
    b = x.bit_length()-1
    low2, high2 = series(Q(2))
    low, high = series(Q(x, 2**b))
    return b*low2 + low, b*high2 + high


def check():
    if not __debug__:
        raise RuntimeError("Run without -O so that checks are enabled")
    assert k == 168779538 and H == 168781723 and T//2 < k-1 and H < T
    N = length()
    assert H-k+2 == 2187 and sum(r % 2 == 0 for r in range(k-1,H+1)) == 1093
    assert N.bit_length() == 61182 and 10**18417 < N < 10**18418
    assert N % (6*m) == 2*m and N % (2*T) == T
    assert q*D == m*m*B
    assert 167*m*m*B < 100*N < 168*m*m*B
    assert 42407 < 61181*log_bound(2)[0] < 61182*log_bound(2)[1] < 42409
    assert 42391 < u*log_bound(3)[0] < u*log_bound(3)[1] < 42393
    print('order, dyadic part, bits, decimal digits', k, T, N.bit_length(), 18418)
    print('3-class data', m, q, u, (100000*N)//(q*D), N % (2*q))
    for j, p in enumerate(limits, 1):
        phi = (p-1)*p**(j-1)
        threshold = 42406 if j == 1 else 42412
        assert (k-1)*log_bound(p)[0] > threshold*phi
    assert (k-1)*log_bound(4096)[0] > 42412*4095
    print('lower bounds for the compulsory odd powers: pass')
    assert (H+1)*log_bound(2)[1] < T*38300
    # Minimum possible base in each remaining nontrivial exponent range.
    for j, p in [(2,149), (3,29), (4,11), (5,7), (6,5), (9,3)]:
        assert (H+1)*log_bound(p)[1] < 38300*(p-1)*p**(j-1)
    assert (H+1)*log_bound(42473)[1] < 42350*42472
    small = [p for p in range(42410,42473) if prime(p)]
    assert small[0] == 42433
    assert (H+1)*log_bound(42433)[1] < 42400*42432
    U = sum(p*p**(-(-H//(p-1))) for p in small)
    assert 1000*U < N
    print('first exterior primes', small)
    print('floor of one million times their cost / N', (10**6*U)//N)
    # Numerical bounds for the recurrence and interaction between periods.
    assert 62*log_bound(2)[1] < 43
    assert log_bound(6)[1] < Q(18,10)
    assert (1+63*(H+1)*(H+2)//2) < 2**62
    assert 1+62000*(H+1)*(H+2) < 2**73
    assert (61181-271)*log_bound(2)[0] > 42000
    assert Q((H+1)*43,20900-215) < 352000
    assert 215*352000 < 20900*3700
    assert 215*3700 < 20900*39
    assert ((H+1)*2*Q(7,10)*Q(55,100) + 215*352000*Q(9,10)) < 9500*20900
    assert 9500 + Q(31,20)*3700 + Q(215*39,2) < 20900
    assert H+1 < 8200*(20900-215)
    assert 16400*log_bound(P)[1] < P
    assert 8200*log_bound(P)[1] < 2**17 and log_bound(P)[1] < 13
    assert 8200*log_bound(3)[1] < 2*m*3
    assert log_bound(6*q)[1] < 11
    for i in range(1,9):
        t = 3**(8-i)
        assert (H+1-k)*Q(11,10) + 8200*(i-Q(1,2))*Q(11,10)**2 < 4000*(2*3**(i-1))
        assert t*(2*3**(i-1)) == 2*m
    print('recurrence and primary bounds: pass')
    assert H+1+2*P*P < 2**38 and H+P+2*P*P < 2**38
    assert H+18*2**17 < T
    assert P**3*1000 < 2**81 and 81*log_bound(2)[1] < 57
    assert 38300*4400 < H
    assert 38300+Q(18*2**17,4400)+20*13 < 39100
    assert sum(3**(8-j)*2*3**(j-1) for j in range(1,8)) == 7*2*m
    assert k-1+7*2*m-(m-1) == (u+6)*2*m+m
    assert H+7*2*m-(m-1) == (u+7)*2*m - 1
    assert m*18+1 < 42407
    # Raw quadratic moment after removing the 2!.
    l = m//3
    valuation = H + sum((q//(3**j)-1)*2*3**(j-1) for j in range(1,7))
    valuation += 2*(7*2*l-l)
    assert valuation == (3*u+31)*2*l + 2*l-1
    # Every even mod-18 pair reducing to (1,-1) mod 3.
    table = []
    for A in (-8,-2,4):
        for B0 in (-4,2,8):
            b0 = -10 if (A,B0) == (-8,8) else B0
            assert max(abs(2*A-b0), abs(2*b0-A), abs(A+b0)) <= 18
            table.append((A%18,b0%18))
    assert len(set(table)) == 9
    assert sorted((12*x)%18 for x in range(3)) == [0,6,12]
    for b0 in range(0,18,2):
        if b0%3 == 0:
            continue
        assert any((b0+12*x)%18 in (2,16) for x in range(3))
    assert 192*100**3*100 < 51*81*167**3
    total = Q(0)
    # Cancel B^t first. No arithmetic with N^2187.
    for i in range(1,7):
        d = 3**i
        t = q//d
        phi = d-d//3
        ex = Q(H,phi)+sum(Q(3**j,d)*(q//(3**j)) for j in range(1,i))
        ex += sum(q//(3**j) for j in range(i+1,9)) + (t-1)*Q(2*i-1,2)
        assert ex == Q(H,phi) + (i-1)*t + i*(t-1)
        total += 4*d*4**(t-1)*factorial(t-1)*Q(3)**(ceil(ex)-t*(u+14))*Q(100,167)**t
    assert total < Q(4,1000)
    assert max(Q(6,10)+Q(3,5)*Q(51,100), Q(9,5)*Q(51,100)) < Q(92,100)
    assert Q(92,100)+Q(13,1000)+Q(1,1000) < Q(15,16)
    assert 2*13*14 < 1000 and 13*1000 < 20900-215
    print('quadratic residues and derivative costs: pass')
    return N


if __name__ == '__main__':
    check()
