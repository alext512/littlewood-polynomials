"""Integer controls on the schedules and the changed powers for the length cutoff."""
from fractions import Fraction as Q
from math import factorial, isqrt

# log 2 = 2 atanh(1/3), with geometric tail.
LOG = sum(Q(2,(2*i+1)*3**(2*i+1)) for i in range(18))
LOG1 = LOG+Q(9,4*37*3**37)
M = 10**17
I = isqrt(33*M*M)
w, w1 = Q(I-3*M,4*M), Q(I+1-3*M,4*M)
assert Q(5,8)<w<w1<Q(3,4)
def g(u):
    return (1-u)*(2*u-1)
def cap(u):
    return 2*u*(2*u-1)
assert Q(3,4)*g(w)>Q(25,294)
assert Q(3,2)-w<Q(6,7)
assert cap(w1)<LOG and Q(30,49)<LOG
assert Q(5,6)*g(Q(6,7))==Q(25,294)
assert Q(7,10)*Q(25,294)==Q(5,84)


def small(d, b, h):
    # P = (log 2)*2**d/b, H=2**h. Do not construct H.
    y = b*h-(1<<d)
    if y<0:
        return False
    if y>4*b*h.bit_length():
        return True
    assert ((1<<y)>=(h*LOG)**(4*b))==((1<<y)>=(h*LOG1)**(4*b))
    return (1<<y)>=(h*LOG1)**(4*b)


def plan(h):
    rows = []
    for b in (1,3,5):
        d = (b*h).bit_length()-1
        while not small(d,b,h):
            d -= 1
        assert small(d,b,h) and not small(d+1,b,h)
        rows.append((Q(1<<d,b), b, d))
    x,b,d = max(rows)
    A,A1 = (Q(30,49),)*2 if b==3 else (cap(w),cap(w1))
    v = 2*d
    while (1<<v)*v*b*b>A*LOG*(1<<(2*d+1)):
        v -= 1
    assert (1<<(v+1))*(v+1)*b*b>A1*LOG1*(1<<(2*d+1))
    assert x*(1<<v)*b==(1<<(v+d))
    assert x>=({1:Q(3,4),3:Q(5,6),5:Q(4,5)}[b])*(h-4*h.bit_length())
    return b, d, v


def check(b,d,v):
    a = v-d
    T,m = 1<<v, b<<(v-d)
    assert a>0
    jmax = m.bit_length()
    sm = m.bit_count()
    dyads = [(1<<i,m>>i) for i in range(jmax)]
    D = sum(g*j for g,j in dyads)
    assert D==sum((i+1)*(1<<i) for i in range(jmax) if m&(1<<i))
    assert sum(j for g,j in dyads if g>1)==m-sm
    k = T-1-D
    assert T//2<=k<T and k%2
    # Cover all n from X to 2X by consecutive powers of two.
    f = factorial(m)
    lo = (k+3*m-sm+f.bit_length()-1)//(m+1)
    nu = {1:Q(1,2),3:Q(3,4),5:Q(5,8)}[b]
    assert lo+2<=(1<<d)//b
    for i in range(v):
        g = 1<<i
        j = m//g
        # n**j < (j!)*2**(k/g) through the top allowed multiplicity.
        assert g*(j*(lo+2)-(factorial(j).bit_length()-1))<k
        # Next strict test fails even at the bottom of the interval.
        assert g*((j+1)*lo-factorial(j+1).bit_length())>=k
        if g>=2:
            assert Q(1+m%g,g)<=nu+Q(1,1<<a)
    return v, m, k


def main():
    # A lower bound must subtract an upper bound on the log of the factorial.
    k,g,lo,j=55,2,10,2
    v=factorial(j+1)
    assert g*((j+1)*lo-v.bit_length()+1)>k
    assert (1<<(g*(j+1)*lo-k))<v**g
    assert g*((j+1)*lo-v.bit_length())<k
    plans = {}
    seen = {1:0,3:0,5:0}
    hs = list(range(256,4097))+[2**a*b//127 for a in range(12,31)
                                                   for b in range(127,254)]
    for h in hs:
        b,d,v = plan(h)
        seen[b]+=1
        plans[b,d,v] = True
    print("cutoff plans",len(hs),"choices",seen,"distinct",len(plans))
    assert min(seen.values())>0
    counts=[check(*p) for p in plans if p[1]<=18]
    print("tested schedules",len(counts),"binary labels",sum(x[0] for x in counts))
    print("largest m",max(x[1] for x in counts),"largest k",max(x[2] for x in counts))
    print("uniform exponents at least",Q(25,294),Q(5,84))


if __name__=="__main__":
    main()
