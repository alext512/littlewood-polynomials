"""Part D, Sections 6-8. Prefix interpolation, masks and stopping."""
from collections import defaultdict
from itertools import combinations, product
from math import comb, prod
from fractions import Fraction as Q
from random import Random


def val(x,p):
    assert x
    c=0
    while x%p==0:
        c+=1
        x//=p
    return c


def prefixes():
    n=targets=rare=rich=shortages=0
    rng=Random(62027)
    for p,h,l,c,d in product([2,3,7,13],[4,6],[1,2],[2,3],[2,4,7]):
        for _ in range(45):
            # A different availability threshold for each prospective reference.
            starts=rng.sample(range(3*p**h),rng.randrange(8,min(42,3*p**h)))
            depth=[rng.randrange(5) for x in starts]
            snapshots=[]
            for e in sorted(set(depth)):
                acc=defaultdict(set)
                for x,y in zip(starts,depth):
                    if y<=e:
                        acc[x%p**l].add(x%p**h)
                full={x:sorted(values) for x,values in acc.items() if len(values)>=d}
                snapshots.append((e,acc,full))
                if len(full)<c:
                    continue
                labels=sorted(full)[:c]
                take=[full[labels[i%c]][i//c] for i in range(d)]
                assert len(set(take))==d
                loss=max(sum(val(x-y,p) for x in take if y!=x) for y in take)
                assert loss*c<=d*(l-1)*c+d*h
                targets+=1
            limited=[t for t in snapshots if sum(map(len,t[1].values()))<d]
            poor=[t for t in snapshots if len(t[2])<c]
            if limited:
                e,acc,_=limited[-1]
                allrows=set.union(*acc.values())
                assert len(allrows)<d
                assert all(x%p**h in allrows for x,b in zip(starts,depth) if b<=e)
                shortages+=1
            if poor:
                e,acc,full=poor[-1]
                others={t for x,y in acc.items() if x not in full for t in y}
                assert len(others)<d*p**l
                for x,dep in zip(starts,depth):
                    if dep>e:
                        continue
                    a=x%p**l in full
                    b=x%p**h in others
                    assert a!=b
                    rare+=b
                    rich+=a
            n+=1
    assert min(targets,shortages,rare,rich)>0
    print("prefix systems",n,"spread samples",targets,"shortage lists",shortages,
          "long and short labels assigned",rare,rich)


def hitting():
    # Worst case for coverage: demand every r-subset, uniformly. Use the
    # conditional-expectation step by taking a list hitting at least average.
    tests=charge=0
    for m in range(4,12):
        alphabet=range(m)
        for t in (2,3):
            for r in range(t,min(m+1,7)):
                subsets=list(map(set,combinations(alphabet,r)))
                lists=list(combinations(alphabet,t))
                pr=Q(comb(r,t),comb(m,t))
                if 2*t<=r:
                    assert pr>=Q(r,2*m)**t
                left=subsets[:]
                used=[]
                while left:
                    scores=[sum(set(A)<=B for B in left) for A in lists]
                    cnt=max(scores)
                    assert cnt>=pr*len(left)
                    winner=lists[scores.index(cnt)]
                    used.append(winner)
                    left=[B for B in left if not set(winner)<=B]
                assert all(any(set(a)<=b for a in used) for b in subsets)
                assert len(used)*pr<=1+len(subsets).bit_length()
                charge+=len(used)
                tests+=len(subsets)
    print("poor sets covered",tests,"lists charged",charge)


def stop():
    # At every switch choose a descent or try a projection. Use the maximal
    # number of equal masks in this model, and at most one final overshoot.
    tests=0
    for exps in product([4,8,12],repeat=3):
        for cutoff in (2,6,9,12):
            def tree(j,cost):
                if cost>=cutoff:
                    return Q(1),Q(1)
                if j==3:
                    return Q(0),Q(0)
                count=2**(exps[j]//4)
                ua,wa=tree(j+1,cost)
                ub,wb=tree(j,cost+exps[j])
                return ua+ub*Q(count,2**exps[j]),wa+wb*Q(count,2**(exps[j]//2))
            u,w=tree(0,0)
            assert u*u*2**cutoff<=w*w
            assert w<=prod(1/(1-Q(1,2**(e//4))) for e in exps)
            tests+=1
    print("stopping inequalities",tests)


if __name__=="__main__":
    prefixes()
    hitting()
    stop()
