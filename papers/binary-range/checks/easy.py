"""Exact one-level comparisons for the cases outside the delayed proof."""
from fractions import Fraction as R
from math import prod
if not __debug__:
    raise SystemExit("Run with assertions enabled.")

def verify(vtype,Q,r):
    a=[]
    w=Q
    t=r
    while w>1:
        t,d=divmod(t,3)
        w//=3
        a.append(d+1)
    assert t==0
    S=sum(R(1,prod(a[:i+1])) for i in range(len(a)))
    m=3*Q
    target=R(4,25)
    V=m*(R(47,100)-target*S)
    cap=R(999,1000)
    count=prod(a)*(3-(1+r)%2)
    I=count*min(2*V/3,cap*V/(V+cap))
    assert I>target*m
    print(vtype,'Q,r',Q,r,'arity',a,'paths',count,'parent V',V,'guarantee',I,'target',target*m)

def main():
    for r in (0,2):verify('odd',3,r)
    for r in (1,4):verify('odd',9,r)
    for r in (2,5,8):verify('even',9,r)
    for b in range(10):
        q=3**(2+b)
        for t in (2,4):
            for eps in (-2,2):
                k=t*3**(b+1)+eps
                assert q//3<=k<=2*q-q//3
    assert 3**527<2**1000
    assert 3**630<2**999 and 2*4000<9500
    print('all small cases and arithmetic margins passed')
if __name__=='__main__':main()
