"""First finite test for Part P of Littlewood polynomials IX.
No imported research code, generated tables, floating point or disk inputs.
All grid values are lower bounds in fixed-point integer arithmetic.
"""
from functools import lru_cache as memo
from fractions import Fraction
from itertools import product

from bisect import bisect_left
import sys

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

S=10**11
F=range(3)
units=(1,2,4,5,7,8)
Zs=(1,2,3)

def knots(n):
    v=Fraction(1,2)
    a={0,500*S}
    while v<500:
        a.add(int(S*v))
        v*=Fraction(n+1,n)
    for z in Zs:a.add(S*47*3**(z+3)//100)
    return sorted(a)

def mincurve(curves):
    vals=tuple(curves)
    assert vals
    return tuple(map(min,zip(*vals)))
def plus(*curves):
    return tuple(map(sum,zip(*curves)))
def copies(n,A):
    return tuple(n*x for x in A)
def edge(A):
    U=[x+y for x,y in zip(X,A)]
    out=[0]
    for x in X[1:]:
        j=bisect_left(U,x)
        v=((x-U[j-1])*A[j]+(U[j]-x)*A[j-1])//(U[j]-U[j-1])
        assert v>=out[-1]
        out.append(v)
    return tuple(out)
def voltage(z,I):
    m=3**(z+3)
    y=I[X.index(S*47*m//100)]
    return y*25-4*m*S
def digits(x,B):
    a=[]
    while B!=1:
        assert B%3==0
        x,r=divmod(x,3)
        B//=3
        a.append(1+r)
    assert x==0
    return a
def valuation(x):
    assert x>0
    i=0
    while x%3==0:i+=1;x//=3
    return i

# Tables are derived in the quadratic ring with xi^2+xi+1=0.
def build_masks():
    choices={}
    for h in range(18,24):
        e=(h-1)//2
        for x,y in product(range(9),repeat=2):
            z=-x-y
            # divide x+y*xi+z*xi^2 by (1-xi)^h after scaling the row
            a,b=(x-z)*3**e,(y-z)*3**e
            for _ in range(h):
                if (a+b)%3:break
                a,b=(2*a-b)//3,(a+b)//3
            else:
                t,u=(a+b)%3,(-b)%3
                mod=9 if not(t or h%2) else 3
                take=tuple(i for i,v in enumerate((x,y,z)) if v%mod) if (t or u) else ()
                choices.setdefault((h%6,t,u),set()).add(take)
    assert len(choices)==54
    for (h,t,u),sets in choices.items():
        assert all(len(s)==(3-h%2 if t else 2+h%2 if u else 0) for s in sets)
    return choices
def small_rows():
    # Project onto the binomial coordinates in powers of 1-Y^P.
    for a in product(F,repeat=3):
        yield a,(sum(a)%3,(a[2]-a[1])%3,a[2])

MASK=build_masks()
@memo(None)
def move(h,hn,t,u,cor,cary,incumbent):
    # Every second digit is kept explicitly. An unspecified digit on a
    # child can be minimized separately at that child.
    out=set()
    a=h%3
    cc=cary if a==0 else 0
    for f,r in small_rows():
        if any(r[:a]) or r[a]!=t:continue
        if a<2:
            if r[a+1]!=(u-cor)%3:continue
            second=((-1,-1,-1),)
        else:
            second=tuple(p for p in product(F,repeat=3) if sum(p)%3==(u-cor)%3)
        delta=[(hn*(f[k-1]-f[(k+1)%3])-cc)%3 for k in F]
        for active in MASK[h,t,u]:
            for old,g in product(F if incumbent else (-1,),second):
                out.add(tuple((f[k],g[k],delta[k],cc,2 if k==old else int(k in active)) for k in F))
    assert out
    return out

@memo(None)
def path(b):
    if b<0:return zero
    C=999*S
    return tuple(min(2*x//3,C*x//(C+1000*3**b*x)) for x in X)

@memo(95000)
def digit(i,end,H,t,u,corr,cary,birth):
    if u<0:return mincurve(digit(i,end,H,t,Y,corr,cary,birth) for Y in F)
    if i==end:
        n=len(next(iter(MASK[H%6,t,u])))
        return edge(plus(path(birth),copies(max(0,n-int(birth>=0)),path(i))))
    # Minimize after the incoming edge, including the possibility of
    # continuation on an unforced third child.
    scores=[]
    for action in move(H%6,(H//3)%3,t,u,corr,cary,birth>=0):
        child=[digit(i+1,end,H//3,x,y,c,d,(-1,i,birth)[code]) for x,y,c,d,code in action]
        scores.append(edge(plus(*child)))
    return mincurve(scores)

@memo(2000)
def last(i,end,H,width,kind):
    # minimal = only the occupied bases at the first split
    # whole = include extra paths in leading zero rows at that split
    # shifted = all triples allowed on a delayed group
    alternatives=[]
    for row,r in small_rows():
        if any(r[:width-1]) or not r[width-1]:continue
        if kind!='shifted' and sum(bool(x) for x in row)!=width:continue
        vals=[]
        for k,t in enumerate(row):
            if kind=='minimal' and not t:continue
            u=0 if not t and kind=='whole' else -1
            q=(row[k-1]-row[(k+1)%3])%3
            vals.append(digit(i,end,H,t,u,(H-1)*q%3,q,-1))
        alternatives.append(plus(*vals))
    if kind!='shifted':assert len(set(alternatives))==1
    return mincurve(alternatives)

def prefix(I,factors):
    for k in reversed(factors):I=copies(k,edge(I))
    return I
def delayed(z,j,w,H,J,b):
    # Derive the possible competition using the falling factorial directly.
    # H represents a full class modulo 2*3^J. Avoid using information that
    # can depend on its higher digits.
    Q=3**(2+z)
    L=3**z*w+j+Q*(H-1)
    g=L-3
    q=3**b
    h,r=divmod(g,q)
    assert r<2*(q//3)
    t=1+valuation(h)
    if r%2:
        low=max(2,3*(r+1)//2-z)
        if low<=min(t,J):
            # In this small screen no non-unit binomial need be used.
            if z!=1 or r not in (1,3) or L%9!=r+3:return None
            if (r==1 and b==1 and w!=1) or t==low:return None
            t=low
    if t>J or (t>=2 and r and H%6==3):return None
    size=Q*3**t//q
    a,rem=divmod(h-1,size)
    arity=digits(rem,size)
    insert=last(t,J,a+1,arity[-1],'shifted')
    return edge(prefix(insert,arity[:-1]))

def first(row,J):
    z,j,w,H=row
    H+=4*3**J
    widths=digits(3**z*w+j-3,3**(2+z))
    a=widths[-1]
    core=last(0,J,H,a,'minimal')
    others=last(0,J,H,a,'whole')
    # Both strategies have the same continuation above the last group.
    # Test each entire strategy separately.
    for b in reversed(range(1,len(widths)+1)):
        k=widths[b-1]
        if b<len(widths):
            core=copies(k,edge(core))
            others=copies(k,edge(others))
        if k<3:
            aux=delayed(z,j,w,H,J,b)
            if aux is not None:
                core=plus(core,copies(3-k,aux))
                if b<len(widths):others=plus(others,copies(3-k,aux))
    return max(voltage(z,core),voltage(z,others))

# Explicit exceptional cylinders after the finite screen, allowing some
# that could already be discharged. H is the parity-matched residue mod 486.
special={
 (1,0,1):(1,55,109,163,245,247,253,271,325),
 (2,0,1):(1,163,253,271,325),
 (3,0,1):(1,163,253,271,325),
 (2,1,1):(82,244),
 (3,1,1):(82,244),
 (2,0,2):(244,),
 (3,0,2):(244,)}
def initial():
    locked={(z,j,w,H) for (z,j,w),L in special.items() for H in L}
    assert len(locked)==25 and all((H-w-j)%2==0 for z,j,w,H in locked)
    to_test=[(z,j,w,H) for z,j,w in product(Zs,(0,1),units) for H in range((w+j)%2,6,2)]
    n=0
    for J in range(1,6):
        yes=[]
        open_rows=[]
        for row in to_test:
            score=first(row,J)
            if score>=0:yes.append(score)
            else:open_rows.append(row)
        print('depth',J,'inputs',len(to_test),'pass',len(yes),'remaining',len(open_rows),
              'smallest excess in scaled units',min(yes),'/',25*S,flush=True)
        n+=len(yes)*3**(5-J)
        if J<5:
            to_test=[(z,j,w,H+k*2*3**J) for z,j,w,H in open_rows for k in F]
    assert set(open_rows)<=locked,(set(open_rows)-locked)
    assert n+len(open_rows)==8748
    print('covered by first screen',n,'of',8748,flush=True)

def setup(n):
    global X,zero
    X=knots(n)
    zero=tuple(0 for _ in X)
    print('grid',n,'knots',len(X),'scale',S,flush=True)
if __name__=='__main__':
    setup(int(sys.argv[1]))
    initial()
