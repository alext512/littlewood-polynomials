"""Integer / rational constants for the prime 31 example.

Uses the Python 3.11 standard library with assertions enabled. Positive
products are enclosed between two integers times the same power of two.
Only the logarithms below use series. No floating-point arithmetic.
"""
from functools import lru_cache
from fractions import Fraction as Q
from math import ceil, factorial, isqrt

p = 31
m, q, u, T, P, L = p**3, p**4, 1151144, 2**40, 2**25, 2**88
cuts = (3953353, 1367, 107, 29, 13, 7, 5, 5, 3, 3, 3)
K = m*(30*u+2)-1
W = m*(30*u+32)-2
k = K+13*m
H = k+m-1


def series(y):
    assert isinstance(y, Q) and 1 <= y <= 2
    z = (y-1)/(y+1)
    lo = 2*sum(z**j/j for j in range(1, 32, 2))
    return lo, lo + 2*z**33/(33*(1-z*z))


ln2 = series(Q(2))


@lru_cache(None)
def log_pair(n):
    assert n > 0
    e = n.bit_length()-1
    a, b = series(Q(n, 2**e))
    return a+e*ln2[0], b+e*ln2[1]


def lo(x):
    return log_pair(x)[0]


def hi(x):
    return log_pair(x)[1]


def base():
    # Keep loB * 2^e <= B <= hiB * 2^e; also keep B mod 2q.
    n = 3953500
    ok = bytearray(b'\1')*(n+1)
    for i in range(2, isqrt(n)+1):
        if ok[i]:
            ok[i*i::i] = bytes((n-i*i)//i+1)
    primes = [i for i in range(3, n+1, 2) if ok[i]]
    loB = hiB = T
    r = T % (2*q)
    e = 0
    for limit in cuts:
        for i in primes:
            if i > limit:
                break
            loB *= i
            hiB *= i
            r = r*i % (2*q)
            if hiB.bit_length() > 152:
                loB >>= 24
                hiB = (hiB+(1 << 24)-1) >> 24
                e += 24
    assert r == 14*m
    a = lo(loB)+e*lo(2)
    b = hi(hiB)+e*hi(2)
    assert Q(3953038104,1000) < a < b < Q(3953038105,1000)
    assert a > (u+7)*hi(p)+hi(134980)-lo(100000)
    assert b < (u+7)*lo(p)+lo(134981)-hi(100000)
    assert loB.bit_length()+e == hiB.bit_length()+e == 5703029
    assert 1716783*hi(10) < a+lo(3) < b+hi(3) < 1716784*lo(10)
    print("B", loB, hiB, e, r)
    return primes


def den(i, t):
    return t**(i-1)*(t-1)


def competition(primes):
    assert 1 << 39 < K < W < T
    assert W-K+1 == 893730 and H-k+1 == 29791
    assert (K, W, k, H) == (1028811986701,1028812880430,
                             1028812373984,1028812403774)
    for i, t in enumerate(cuts[1:], 2):
        assert K*lo(t) > 3953043*den(i,t)
    g = cuts[0]
    assert [t for t in primes if 3953317 <= t < 3953473] == [
        3953317, 3953353, 3953393, 3953437]
    assert K*lo(3953317) > 3953043*3953316
    for end, r in [(11,K), (23,K+6*m)]:
        assert hi(end+1)+Q(3953038105,1000) < 3953043
        assert Q(3953038105,1000)+hi(end)+Q(1,1000000)-lo(g-1)/2 < r*lo(g)/(g-1)
    assert K*lo(31) > 3953013*(q-m)
    assert (W+1)*hi(31) < 3953018*(q-m)
    assert 3953013 > m*(3953043-3953013)
    print("K W k H", K, W, k, H)
    print("mandatory B up to 11B and from row 7 up to 23B: pass")


def exterior(primes):
    # For p=31 handle the four entries separately. Higher powers exceed
    # the frequency bound specific to this prime.
    for i in range(2, 13):
        t = next(v for v in primes if v != p and
                 (i > len(cuts) or v > cuts[i-1]))
        assert (W+1)*hi(t) < 3946000*den(i,t)
    first, second = 3953393, 3953437
    assert (W+1)*hi(first) < 3953000*(first-1)
    assert (W+1)*hi(second) < 3952959*(second-1)
    assert hi(4) + (1+ceil(Q(W, first-1)))*hi(first) + 6*hi(10) < 3953038
    assert hi(4) + 3*hi(P) + 10*hi(10) < 3953038-3952959
    assert W+1 > 260000*3946000
    assert 3946000 + Q(25*2**24,260000) + 27*hi(P) < 3949000
    assert hi(4) + 2*hi(P) + 10*hi(10) < 3953038-3949000
    print("exterior prime and power costs: pass")


def frequencies():
    # The moment and q-class columns, and the deleted-site estimate.
    assert W+1+q < 2**40
    assert (W+1+q)*(W+3)*2+1 < 2**82
    assert 2*4100*2**82 < 2**96
    assert 4*L**3*2 < 2**300
    assert 8*L**3*2**96 == 2**363
    assert 363*hi(2)+hi(3953038)-3953038 < -3952000
    assert 1+89*(W+1)*(W+2)//2+89*q < L
    assert hi(L) < 61 and hi(6*L) < 63
    assert 3953038-61-63 > 3952000
    assert 5*61 < 310
    assert (W+1)*62 < 33000000*(1970000-310)
    assert 33000000*310 < 5200*1970000
    assert 5200*310 < 1970000
    assert hi(2) < Q(7,10) and hi(3)/2 < Q(55,100)
    assert (hi(2)+hi(3))/2 < Q(9,10)
    assert 2*(W+1)*Q(7,10)*Q(55,100)+310*33000000*Q(9,10) < 410000*1970000
    assert 410000+310*5200//2 < 1970000
    assert W+1 < 530000*(1970000-310)
    assert q-m < 530000*lo(31)
    assert P > 1060000*hi(P) and 2**24 > 530000*hi(P)
    assert 30*31**4 > 530000*hi(31)
    assert W+1+310*530000 < Q(1002,1000)*(W+1)
    assert Q(1002,1000)*3953000 < 1970000+3952000
    for i in range(1,5):
        assert 530000*(i-1+Q(1,30))*hi(31)**2 < 10000*den(i,31)
    assert hi(6*q) < 16
    print("character bounds: pass")


def construction():
    assert W+25*2**24 < T
    assert W+1+2*P**2+P < 2**52
    assert hi(P) < 18 and 2*2**24*hi(P)**2 + P*hi(P) < K
    for r, div, expected in [(H, 1, (-162858,-3333,-48)),
                             (W, 4, (-146970,-2820,-31))]:
        for i in (1, 2, 3):
            d = p**i
            t = q//d
            v = Q(r,den(i,p)) + (i-1)*t + i*(t-1)
            assert v == (Q(r,den(i,p)) + (i-1)*t +
                         sum(q//(p**j) for j in range(i+1,5)) +
                         (t-1)*(i-Q(1,30)))
            exponent = ceil(v)-t*(u+7)
            assert exponent == expected[i-1]
            assert 4*d*4**(t-1)*factorial(t-1)*10**8 < div**t * p**(-exponent)
    for h in range(1,24):
        C = 134980*h//100000
        assert C == 134981*h//100000
        assert 100000*C < Q(9986,10000)*134980*h
        assert 134980*h-100000*C >= 4000
    assert 31 == 134980*23//100000
    assert 1 + 6*hi(10) < 3953038
    assert K == m*(30*u+1+1)-1 and W == K+30*m-1
    print("integral lift, cap and derivative costs: pass")


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run without -O so that checks are enabled")
    primes = base()
    competition(primes)
    exterior(primes)
    frequencies()
    construction()
