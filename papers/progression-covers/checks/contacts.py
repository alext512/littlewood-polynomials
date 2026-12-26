"""An analytic two-label control of the incremental estimate, using Decimal.
These are numerical checks. The identities being sampled have closed forms at m=2.
"""
from decimal import Decimal as D, localcontext
from itertools import product


def avg(it):
    v = list(it)
    return sum(v)/len(v)


def solve(A, B):
    # Q=16(x-1/2)^2-1. The d-signed negative interval has width R/2.
    # Choose the constant displacement so E R=1, also killing the linear d moment.
    cells = list(product(A, B, [-1,1]))
    def r(a, row):
        u,v,d=row
        return (1-a-d*(u+v)).sqrt()
    a = D(0)
    for _ in range(9):
        R = [r(a,row) for row in cells]
        a += 2*(avg(R)-1)/avg(1/t for t in R)
    samples = [(u,v,d,r(a,(u,v,d))) for u,v,d in cells]
    assert abs(avg(t for u,v,d,t in samples)-1) < D('1e-93')
    mean = avg(d*(1-t) for u,v,d,t in samples)
    one = [avg(d*(1-t) for u,v,d,t in samples if u==x)-mean for x in A]
    two = [avg(d*(1-t) for u,v,d,t in samples if v==x)-mean for x in B]
    loss = avg(t**3 for u,v,d,t in samples)/3-D(1)/3
    return mean, one, two, loss


def test():
    for a,b in [(D('1e-3'),D('1e-18')), (D('1e-5'),D('1e-25'))]:
        mean, first, second, loss = solve([-a, D(0), a], [-2*b,-b,D(0),b,2*b])
        h = first[-1]
        assert abs(mean) < D('1e-93') and abs(h+first[0]) < D('1e-93')
        # For the one-label solution, 2s + sqrt(s^2+h^2)=3.
        # Its three half-width factors are s-h, 3-2s, s+h, with d reversing the order.
        s = 2-(1+h*h/3).sqrt()
        old = ((s-h)**3+(3-2*s)**3+(s+h)**3-3)/9
        step = avg(t*t for t in second)
        relative = (loss-old)/step
        assert step < old*D('1e-24') and abs(relative-1) < 10*a*a
        print("amplitudes",a,b,"relative cost",format(relative,'.19f'))
        # Nonsymmetric values can have a nonzero common mean at cubic order.
        bad = solve([-2*a, a, a], [D(0)])[0]/a**3
        assert abs(bad+D(1)/8) < a*a
        print("unpaired mean / a^3",format(bad,'.18f'))


if __name__ == "__main__":
    with localcontext() as ctx:
        ctx.prec = 100
        test()
