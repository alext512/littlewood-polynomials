"""Exact checks for the cubic correction. CPython 3.11, no external packages."""
from fractions import Fraction as F
from itertools import product
from math import comb, isqrt

# Normalized integrals on each channel. Ordinary moments include the odd rows.
def integral(x, y, j):
    return (y**(j+1)-x**(j+1))/(j+1)


def box(x, w, j):
    left, right = max(F(-1), x-w), min(F(1), x+w)
    return integral(left, right, j)/(right-left)


def controls(a, u):
    labels = (-2*u, u, u)
    w = 4*u*u
    bs = (1, -1) if a else (0,)
    data = [(b, e, z, -e*(a*b+z/2)) for b, e, z in product(bs, (-1, 1), labels)]
    size = len(data)
    for b, e, z, x in data:
        assert abs(x)+w < 1
        assert e*(integral(x,F(1),0)-integral(F(-1),x,0)) == 2*a*b+z
        assert integral(x,F(1),1)-integral(F(-1),x,1) == 1-x*x
    v = sum((x*x for b,e,z,x in data),F())/size
    assert v == a*a + sum(z*z for z in labels)/12
    def step(j):
        return sum(e*(integral(x,F(1),j)-integral(F(-1),x,j)) for b,e,z,x in data)/size
    def move(j):
        return sum(b*z*box(x,w,j) for b,e,z,x in data)/size
    # Conditional masses separately. The perturbation is allowed to be nonzero jointly.
    for index in range(3):
        for val in {row[index] for row in data}:
            assert sum(b*z for b,e,z,x in data if (b,e,z)[index] == val) == 0
    if a:
        assert (move(2)-a*a*move(0))/(2*a) == sum(z*z for z in labels)/6
    for j in range(13):
        if j%2:
            assert step(j)==move(j)==0
        else:
            terms = []
            for l in range(1,j+2,2):
                terms.append(2*comb(j+1,l)*a**(j+1-l)*sum((z/2)**l for z in labels)/(3*(j+1)))
            assert terms[0]==0 and step(j)==sum(terms)
            if j:
                assert terms[1]==sum(z**3 for z in labels)*j*(j-1)*a**(j-2)/72

    tests=0
    for q,tau in product((F(0),F(1,3),F(1)),(-1,1)):
        if q==a: continue
        e=-tau if q>a else tau
        b=-e if a else 0
        xs=[-e*(a*b+z/2) for z in labels]
        assert all(tau*e*(q-x)<-2*w for x in xs)
        def J(j):
            # Two of four channels. Signed mass 2*tau on each, opposite at its switch.
            return sum(2*tau*(box(q,w,j)-box(x,w,j)+box(-q,w,j)-box(-x,w,j)) for x in xs)/12
        scale=J(2)/move(2) if a else 0
        def Jp(j):return J(j)-scale*move(j)
        assert Jp(0)==0 and (not a or Jp(2)==0)
        assert all(Jp(j)==0 for j in (1,3,5))
        assert abs(sum(abs(q-x) for x in xs)/3 - abs(q-a))<=u
        # Apply the corrected direction to (t^2-a^2)^2.
        assert abs(Jp(4)-2*a*a*Jp(2)-tau*(q*q-a*a)**2)<=20*u
        tests+=1
    return tests


def cheb(m):
    p,q=[1],[0,1]
    for _ in range(m):
        r=[0]+[2*c for c in q]
        for j,c in enumerate(p):
            r[j]-=c
        p,q=q,r
    return p


def check_polynomial(k):
    if k%4==0:
        q=cheb(k-3)
        assert not any(q[::2]) and abs(q[1])==k-3
    else:
        d=k-8
        q=cheb(d)
        assert not any(q[1::2])
        # T_d(a)=0 and |T'_d(a)|/sqrt(2)=d at a^2=1/2.
        assert sum(c*F(1,2)**i for i,c in enumerate(q[::2]))==0
        assert abs(sum(2*i*c*F(1,2)**i for i,c in enumerate(q[::2])))==d
        # 8-(1+x)(5-x^2) = (x-1)^2(x+3)
        for x in (F(0),F(1,2),F(1),F(4,3)):
            assert 8-(1+x)*(5-x*x)==(x-1)**2*(x+3)

def lift11(v,e):
    T=2**v
    k=T-1-e
    assert k%10==2
    D=11**((k-2)//10)
    step=2*T*765765
    n0=T*pow(T,-1,765765)*(2*(765765//11)*pow(765765//11,-1,11))
    if n0%(2*T)==0: n0+=T*765765
    n0%=step
    assert n0%(2*T)==T and n0%22==2 and n0%(765765//11)==0
    E=66*D**2
    B2=8*2**k
    trial=isqrt(B2+E)
    start=n0+step*((trial-n0)//step+1)
    assert (start-step)**2<=B2+E<start**2 and start%(2*T)==T
    # Size of the cubic term using the lower bound k-8 on C.
    scaled=242*(k-8)*D**3//(B2*step)
    return (v,e,scaled.bit_length())


def eleven():
    out=[]
    for a,b in product((-1,1), repeat=2):
        for i in [None]+list(range(2,11)):
            for x in ((-2,2) if i is not None else (0,)):
                z=[a,b]+[0]*9
                if i is not None: z[i]=x
                if sum(z):continue
                # Two synthetic divisions modulo 11.
                w=z[:]
                for _ in range(2):
                    for j in range(len(w)-1,0,-1):
                        w[j-1]=(w[j-1]+w[j])%11
                    if w[0]%11:break
                    w=w[1:]
                else: out.append(z)
    assert len(out)==2
    for z in out:
        assert all(z[i]==z[(1-i)%11] for i in range(11)) and z[6]==-2*z[0]
        assert 11*sum(x*x for x in z)==66 and 121*abs(sum(x**3 for x in z))==726
    return list(enumerate(out[0]))


if __name__=="__main__":
    n=sum(controls(a,F(1,d)) for a in (F(0),F(7,10)) for d in (100,103,10007,10**6))
    print("rational sets",8,"ordinary powers",8*13,"corrected contacts",n)
    for k in range(12,513,2):check_polynomial(k)
    print("Chebyshev derivative checks",251)
    print("eleven one of two",[(i,x) for i,x in eleven() if x])
    assert 11**4<2**15 and 11**3>2**10
    print("v e cubic scale in steps bit lengths",[lift11(v,3 if v%4==0 else 1) for v in range(6,17,2)])
