"""Arithmetic checks for the lower bounds, independent of any asymptotic onset."""
from itertools import product
from math import comb, factorial, isqrt, prod
from fractions import Fraction as Q


def divisible(v, k):
    # Solve (1-z)^k H = v in the integral cycle, not over rationals.
    p = len(v)
    for i in range(k):
        if sum(v):
            return False
        if i+1 == k:
            return True
        t = 0
        u = []
        for x in v:
            t += x
            u.append(t)
        if sum(u) % p:
            return False
        c = sum(u)//p
        v = tuple(x-c for x in u)
    return True


def minima(p, s):
    # Enumerate up to the elementary trial cap. Prune at current best.
    ans = []
    tests = hits = 0
    for b in range(p):
        odd = tuple((int(i < b)+(b % 2)) % 2 for i in range(p))
        cap = p*p*sum(odd)
        best = [cap, cap]
        values = [tuple(sorted(range(-isqrt(cap)+(isqrt(cap)+u)%2,
                                     isqrt(cap)+1, 2), key=abs)) for u in odd]
        def visit(w, mass, cost):
            nonlocal tests, hits
            i = len(w)
            if i == p-1:
                if (-mass)%2 != odd[i] or cost+mass*mass > best[1]:
                    return
                w += (-mass,)
                tests += 1
                via = divisible(w, s)
                assert via == all(sum(comb(j, h)*x for j, x in enumerate(w)) % p == 0
                                  for h in range(1, s))
                if not via:
                    return
                hits += 1
                norm = cost+mass*mass
                best[0] = min(norm, best[0])
                if all(w[j] == -w[(b-1-j)%p] for j in range(p)):
                    best[1] = min(norm, best[1])
                return
            for z in values[i]:
                new = cost+z*z
                if new > best[1]:
                    break
                if (mass+z)**2 <= (p-i-1)*(best[1]-new):
                    visit(w+(z,),mass+z,new)
        visit((),0,0)
        assert all((u-sum(odd))%4 == 0 for u in best)
        ans.append(tuple(best))
    for lev in zip(*ans):
        assert sum((max(lev)-x)%4 == 2 for x in lev) >= (p-3)//2
    return tests, hits, ans


def cost_control():
    total = hit = rows = 0
    for p,s in [(3,1),(3,2),(5,1),(5,2),(5,3),(5,4),(7,1),(7,2),(7,3)]:
        cnt, yes, a = minima(p,s)
        rows += 2*p
        total += cnt
        hit += yes
        if s == 3:
            print("normalized costs p,s",p,s,a)
    print("integer tests",total,"passing",hit,"minima",rows)


def binary():
    checks = 0
    for a in range(2, 10):
        m = 1 << a
        T = 16*m*m
        k = T-1-m*(a+1)
        r = m+1
        assert k%2 == 1 and T//2 < k
        # X^r = D * 2^b. All comparisons first strip the powers of two.
        D, b = 4**m*factorial(m), k+m-1
        def below(j,g):
            # X^j/j! < 2^(k/g) by comparing the (r*g)-th powers.
            x,y = D**j, factorial(j)**r
            # The leading binary exponents usually suffice, including for large g.
            lhs = (x.bit_length()-1+b*j)*g
            low = (y.bit_length()-1)*g+k*r
            if lhs+g <= low:
                return True
            if low+g <= lhs:
                return False
            z = k*r-b*j*g
            return x**g << max(-z,0) < y**g << max(z,0)
        for h in range(a+3):
            g = 2**h
            j = m//g
            assert below(j,g) and not below(j+1,g)
            checks += 1
        # The main quotient is odd. Verify one scaled instance of the lift itself.
        assert sum((1 << h)*(m//(1 << h)) for h in range(a+1)) == T-1-k
    m, k = 4, 51
    T = 64
    v = [(-1)**i * comb(k,i) for i in range(k+1)]
    for g in (1,2,4):
        for _ in range(m//g):
            v = [a+b for a,b in zip(v+[0]*g,[0]*g+v)]
    assert len(v) == T and all(x%2 for x in v)
    assert all(v[i] == -v[-1-i] for i in range(T))
    mom = [sum(x*(-1)**i * i**h for i,x in enumerate(v)) for h in range(m+1)]
    assert mom == [0]*m+[factorial(m)*2**(k+m-1)]
    print("binary levels",checks,"and signed Taylor coefficient",mom[-1])


def steps():
    # k=61 gives remaining order one after removing whole scalar factors.
    k = 61
    ps = (5,7,11,13)
    def cost(p,b):
        l = (k-1)//(p-1)
        assert k-1 == l*(p-1)
        return (b if b%2 == 0 else p-b)*p**(2*l+1)
    good = [[b for b in range(p) if ((b if b%2 == 0 else p-b)-(p-1)) % 4]
            for p in ps]
    # Check every permitted starting pattern and sample the steps for each changed prime.
    trials = 0
    for start in product(*good):
        old = sum(cost(p,b) for p,b in zip(ps,start))
        for i,p in enumerate(ps):
            for d in range(1,p):
                h = prod(ps[:i])*d
                q = prod(ps[i+1:i+2])
                j = 128*q*((1-start[i])*pow(128*q*h,-1,p) % p)
                assert 0 < j <= 128*q*p
                new = [(b+j*h)%r for b,r in zip(start,ps)]
                assert new[i] == 1 and new[:i] == list(start[:i])
                if i+1 < len(ps):
                    assert new[i+1] == start[i+1]
                assert sum(cost(r,b) for r,b in zip(ps,new)) > old
                trials += 1
    print("price-increasing advances",trials)


def constant():
    d=10**14
    r=isqrt(105*d*d)
    lo, hi=(7+Q(r,d))/28, (7+Q(r+1,d))/28
    assert 14*lo**2-7*lo < 1 < 14*hi**2-7*hi
    assert Q(10558219,10**8)**2 < (1-hi)**2*(2-1/lo)/(1+2*hi)**2
    assert (1-lo)**2*(2-1/hi)/(1+2*lo)**2 < Q(10558220,10**8)**2
    print("0.10558219 < second exponent < 0.10558220")


if __name__ == "__main__":
    cost_control()
    binary()
    steps()
    constant()
