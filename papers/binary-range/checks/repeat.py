"""Second finite test for Part P, using explicit allocations of test current.
No optimization over child masks or terminal assignments. The condition on c
is deliberately weakened. A cap on d represents all greater delays.
"""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
import check as ver
from check import memo,S,plus,copies,edge,prefix,voltage,special
from fractions import Fraction as R

@memo(None)
def demand(i,n,m,b):
    # n initial paths. For l>=1 use m[l-1] leading parents and b[l-1]
    # fresh children of each at that layer, whatever the incumbents do.
    L=len(m)
    assert L==len(b) and n in (2,3)
    y=[R(x*t,3**l) for l,(x,t) in enumerate(zip(m,b),1)]
    total=n+sum(y)
    loss=sum(1+sum(y[j:])/x for j,x in enumerate(m))
    cap=R(999,1000*3**i)
    # Lower solution of W >= cap*alpha*(loss + max(3/2,1/(1-alpha))).
    # All comparisons integer after clearing the small denominators.
    def calc(W):
        lo,hi=0,S
        a=W*cap.denominator*loss.denominator
        c=cap.numerator*loss.numerator
        k=cap.numerator*loss.denominator
        while hi-lo>1:
            t=(lo+hi)//2
            left=a-c*t
            if left*2>=3*k*t and left*(S-t)>=k*t*S:lo=t
            else:hi=t
        return int(cap*total*lo)
    return edge(tuple(calc(v) for v in ver.X))

def birth(i,n=2):
    # Available regardless of the following digits.
    return demand(i,n,(1,1,1),(1,1,1))

def fixed(i,H):
    # Use three further levels of a known height.
    n=3-H%2
    m=[]
    b=[]
    a=1
    for _ in range(3):
        a*=1+H%3
        m.append(a)
        H//=3
        b.append(2-H%2)
    return demand(i,n,tuple(m),tuple(b))

def attach(A,B,k):return plus(A,copies(k,B))
def whole(A,k,b):
    # A includes the edge to a final base. Here there are k initial full
    # levels and b+1 singletons, then the edge into the whole missing class.
    return edge(prefix(A,(3,)*k+(1,)*b))

def mixed(z,j,w,tie):
    # Counts n1 per occupied final group and n2 per preceding group.
    # Lose at most one sibling per group at one level only.
    # In either case n1*w+n2 is at least three.
    assert (j,w) in ((0,2),(1,1)) and z>=2
    a=1+j
    k=w
    core=fixed(0,1+3**4) # H even and 1 mod 81
    last=whole(birth(5),4,0)
    prior=whole(birth(5),4,1)
    # tie describes which of two adjacent shifts might lose a contribution.
    n1,n2=((1,3-k) if tie==0 else (2,2-k))
    assert n1*k+n2>=3
    I=copies(k,attach(core,last,n1))
    I=attach(edge(I),prior,n2)
    I=prefix(I,(a,)+(3,)*(z-1))
    away=prefix(fixed(1,1+3**3),(2,)+(3,)*(z-2)+(w,1))
    return attach(I,edge(away),3-a)

def c_branch(i,p,b,c):
    # c even, first nonzero among digits of c-1 creates a second
    # child. With no such digit in the last b+1 places the height is even.
    h,r=divmod(c-1,3**(b+1))
    u=ver.digits(r,3**(b+1))
    return edge(prefix(copies(u[-1],birth(i,3-(h+1)%2)),(3,)*p+tuple(u[:-1])))

def large(z,d,c):
    assert z>=2 and d>=2 and c%2==0 and c%3
    I=fixed(0,1+3**d*c)
    for k in (0,1):
        if k:I=edge(I)
        I=attach(I,c_branch(d+k+1,d+k,k,c),2)
    I=prefix(I,(1,)+(3,)*(z-1))
    # Other first-digit components. Three further shifts inside each.
    A=fixed(1,1+3**(d-1)*c)
    for k in (0,1,2):
        if k:A=edge(A)
        A=attach(A,c_branch(d+k+1,d+k-1,k,c),2)
    A=prefix(A,(2,)+(3,)*(z-2))
    return attach(I,edge(A),2)

def small(d,c):
    assert c%2==0 and c%3
    delta=min(3,ver.valuation(c-1))
    I=fixed(0,1+3**d*c)
    for k in range(3):
        if k:I=edge(I)
        t=d+1+k
        if delta<=k:
            A=c_branch(t,d+k,k,c)
        else:
            A=birth(t,3)
            for l in range(k+1):
                if l:A=edge(A)
                r=delta-k+l
                # Take just one newly triggered sibling. Actual delay >= r
                # even if the arithmetic term occurs earlier than nominal.
                A=attach(A,whole(birth(t+r),r-1,l),1)
            A=edge(prefix(A,(3,)*(d+k)))
        I=attach(I,A,2)
    return I

def test():
    mode={}
    for (z,j,w),res in special.items():
        modes=set()
        if (j,w)!=(0,1):
            assert all((h-1)%81==0 for h in res) and z>=2
            for t in (0,1):modes.add((t,))
        else:
            # H mod 3^5 and c mod 3^3 suffice for the supports, plus
            # enough information for the early height at d=0,1.
            for d in range(6):
                for c in range(2,2*3**5,2):
                    if c%3==0:continue
                    h=(1+3**d*c)%486
                    if h in res:modes.add((d,c%54))
            covered=set((1+3**d*c)%486 for d in range(6) for c in range(2,486,2)
                        if c%3 and (d,c%54) in modes)
            assert set(res)<=covered
            if z>=2:assert all(d>=2 for d,c in modes)
        results=[]
        for x in sorted(modes):
            I=(mixed(z,j,w,*x) if (j,w)!=(0,1) else
               small(*x) if z==1 else large(z,*x))
            delta=voltage(z,I)
            results.append((delta,x))
        mode[z,j,w]=results
        u,state=min(results)
        print(z,j,w,'tests',len(modes),'worst',state,'excess',u,'/',25*S,
              'fails',len([1 for n,_ in results if n<0]),flush=True)
    misses=[(key,x,delta) for key,v in mode.items() for delta,x in v if delta<0]
    print('total',sum(map(len,mode.values())),'failures',len(misses),'first',misses[:12],flush=True)
    assert not misses
if __name__=='__main__':
    ver.setup(int(sys.argv[1]))
    test()
