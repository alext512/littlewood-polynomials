"""Projection onto a fixed list and its exact greedy threshold test."""
from fractions import Fraction as Q
from itertools import combinations
from math import isqrt, pi, sqrt


def jump(x, y):
    return y - x/(2-x*y)


def peak(out):
    return max([out[0]] + [jump(x, y) for x,y in zip(out,out[1:])])


def exact_envelope(out):
    # For each pair, include crossings with both branches, even if inactive.
    times = {Q(0), Q(1)}
    for x in out:
        for y in out:
            times.add(x/(2-x*y))
    times = sorted(times)
    costs = []
    for t in times:
        levels = [max(x,2/x-1/t) if t else x for x in out]
        u = min(levels)
        assert t==1 or all(x>t for x,c in zip(out,levels) if c==u)
        costs.append(u-t)
    return max(costs)


def enumeration():
    labels = [Q(i,12) for i in range(1,13)]
    lists = []
    for j in range(1,6):
        opt = 1
        for seq in combinations(labels[:-1], j-1):
            out = seq+(Q(1),)
            a = exact_envelope(out)
            assert a==peak(out)
            lists.append(out)
            opt = min(opt,a)
        # Discrete greedy restricted to the same grid.
        w = max(x for x in labels if x<=opt)
        for _ in range(j-1):
            w = max([w]+[q for q in labels if q>w and jump(w,q)<=opt])
        assert w==1
        smaller = [x for x in labels if x<opt]
        if smaller:
            u = max(smaller)
            for _ in range(j-1):
                u = max([u]+[q for q in labels if q>u and jump(u,q)<opt])
            assert u<1
        print("grid budget",j,"best",opt)
    print("full envelopes",len(lists))


def schedules():
    # Check all groups in the upper calculation on a rational grid of w,t and tau.
    checked = 0
    for i in range(1,16):
        for j in range(i+1,17):
            steps = (Q(i,16),Q(j,16),Q(1))
            for l in range(1,12):
                w=Q(l,12)
                for m in range(1,l+1):
                    t=Q(m,l)
                    for h in range(m,13):
                        tau=Q(h,12)
                        if tau>w:
                            continue
                        # tau=w means a fully forced band. Only a higher step is needed.
                        if tau==1:
                            continue
                        d=min(steps,key=lambda x:max(x,2/x-1/tau))
                        assert d>tau
                        cost=d
                        if d<=w:
                            assert t<1 and tau<w
                            assert w/d<w/tau
                            cost=max(d,2*w*w/d-w/t)
                        assert cost-tau<=peak(steps)
                        checked += 1
    print("rescaled admissible choices",checked)


def exact():
    for num, den in ((5857864,10**7),(5635083,10**7)):
        lo,hi=Q(num,den),Q(num+1,den)
        def lower(x):
            t=x/(2-x)
            return 1-t if num==5857864 else 1-6*t/(5+t)
        assert lower(lo)>lo and lower(hi)<hi
    print("two-step thresholds bracketed to 1e-7")


def numerical():
    # The following floating-point calculations are illustrative only.
    a = sqrt((5-sqrt(17))/2)
    c = jump(a,a)
    A = a*(6+a*a)/(2-a*a)**3
    B = 2/(2-a*a)**2
    print("asymptotic constant %.6f" % (pi*pi*B*B/A))
    for J in (2,4,8,32,128,512,2048):
        lo,hi=c,1.
        for _ in range(55):
            e=(lo+hi)/2
            x=e
            for i in range(J-1):
                if jump(x,1)<=e:
                    x=1.
                    break
                # (y-e)(2-xy)=x. Choose the smaller root.
                t = 2+x*e
                x = 2*(2*e+x)/(t+sqrt(t*t-4*x*(2*e+x)))
            if x>=1:
                hi=e
            else:
                lo=e
        print("J=%d e=%.10f J^2 gap=%.6f" % (J,hi,(hi-c)*J*J))


if __name__ == "__main__":
    enumeration()
    schedules()
    exact()
    numerical()
