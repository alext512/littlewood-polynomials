"""Small cyclic images and exact optimal steps for the even orders."""
from math import comb
from fractions import Fraction as F
from itertools import product

def divpi(a):
    # In the power basis at 9 reduce X^6=-1-X^3.
    a=a[:6]
    if sum(a)%3:
        return None
    h=sum(a)//3
    c=0
    q=[]
    for j,b in enumerate(a):
        c+=b-(h if j in (0,3) else 0)
        q.append(c)
    assert c==h
    return q

def image(z,k):
    h=(k+1)//6
    v=[(z[i]-z[6+i])*3**h for i in range(3)]
    v.extend((z[i]-z[3+i])*3**h for i in range(3,6))
    for _ in range(k+4):
        v=divpi(v)
        if v is None:
            return False
    return True

def nine():
    count=0
    for b in (6,12):
        par=[(b//9+(i<b%9))%2 for i in range(9)]
        triples=[]
        for r in range(3):
            triples.append([(x,y,-x-y) for x,y in product(range(-4,5),repeat=2)
                            if [x%2,y%2,(x+y)%2]==par[r::3]
                            and x*x+y*y+(x+y)**2<=18])
        for j in (1,3,5):
            best=[100,100]
            for a in product(*triples):
                z=[a[i%3][i//3] for i in range(9)]
                L=z[:3]+[x+y for x,y in zip(z,z[3:6])]
                ok=all(sum(x*comb(i,l) for i,x in enumerate(L))%3==0 for l in range(j))
                for h in (1,4,10):
                    assert ok==image(z,6*h+j-1)
                    count+=1
                if ok:
                    cost=sum(x*x for x in z)
                    best[0]=min(best[0],cost)
                    if all(z[i]==z[(b-1-i)%9] for i in range(9)):
                        best[1]=min(best[1],cost)
            assert best==([6,10] if j==1 else [18,18])
            print("n mod 18",b,"j",j,"minima",*best)
    print("integral comparisons",count)

def binary():
    for v in range(4,11):
        T=2**v
        for e in (1,3):
            k=T-1-e
            A=2**(k//2)
            # Work at i in the two dimensional integer algebra.
            a,b=1,0
            for _ in range(k):
                a,b=a+b,b-a
            a,b=a-b,a+b
            if e==3:
                a,b=0,0
            assert (a,b)==((-A,A) if e==1 else (0,0))
            assert 2**k*(1 if e==1 else 2)==A*A*(1 if e==1 else 2)

def slope():
    rows=0
    L=F(100)
    for shift in (0,50):
        for z in [(1,1,-2),(0,3,1,-1,-3),(1,-1,1,1,1,-1,-2)]:
            # Each center is x0=-eps*s/2. Test against the shift and
            # against the constant function having the same mass.
            Z2=F(sum(j**2 for j in z),len(z))
            Z3=F(sum(j**3 for j in z),len(z))
            moment=slope=0
            for i,j in product(range(4),z):
                s=F(2*shift*[-1,1,1,-1][i]+j)
                eps=(-1)**(1+i)
                a=-eps*s/2
                y=s/(2*L)
                moment-=F(2,3)*eps*a**3
                g=F(1,2)*((a+L)**2*(1+eps*y)+(L-a)**2*(1-eps*y))
                assert g==L**2-s*s/4
                slope+=g
                rows+=1
            assert moment/(4*len(z))==Z3/12
            assert slope/(4*len(z))==L**2-shift**2-Z2/4
    print("rational slope and deficit identities",rows)

if __name__=="__main__":
    nine()
    binary()
    slope()
