"""Fixed period at the two even transitions. CPython 3.11."""
from fractions import Fraction as F
from itertools import product
from random import Random

def switches():
    J=4*9*5*7*11*13*17
    assert 8*71**2>4*100**2 # 1/sqrt(2) < .71
    assert J*(1-(1+F(3,2**40))**-2)<F(4,100)**2
    for p,b in [(2,4),(3,9),(5,5),(7,7),(11,11),(13,13),(17,17)]:
        assert p**4<=2**((p-1)*b)
    count=0
    for m in range(1,10):
        for row in product((-1,1),repeat=m):
            s=sum(row)
            D=sum((4*j-2*(m-1))*b for j,b in enumerate(row))
            assert abs(D)<=m*m-s*s
            assert (D==m*m-s*s)==(list(row)==sorted(row))
            for eps,c in product((-1,1),range(-m,m+1)):
                # Exact integral on [-2m,2m], step width four
                loss=4*m*m+c*c-(eps*D+4*s*c)
                assert loss>=(4*s-2*c)**2//4
                count+=1
    print("discrete positions and linear losses",count)

def sign():
    hits=0
    for a,b,c,d in product(range(-4,5),repeat=4):
        # C = 1+2E up to a multiple of U4.
        M=1+2*(a-b+c-d)
        x,y=1+2*(a-c),2*(b-d)
        V,W=-x-y,x-y
        if abs(M)==abs(V)==abs(W)==1:
            assert x==M and y==0 and -M*(W-V)==-2
            hits+=1
    print("binary lowest data",hits)

def extend():
    R=Random(76)
    cases=shifted=0
    for b,q in [(4,8),(4,16),(4,64),(9,81),(5,25),(7,49)]:
        for l in range(2*q):
            old=[None]*b
            for i in range(b):
                if old[i] is None:
                    old[i]=old[(l-i)%b]=R.randint(-99,99)
            fixed={i:[] for i in range(b) if (l-i)%b==i}
            for i in range(q):
                if (l-i)%q==i:
                    fixed[i%b].append(i)
            nofixed=[i for i in fixed if not fixed[i]]
            assert len(nofixed)<=1
            shift=old[nofixed[0]]%2 if nofixed else 0
            shifted+=shift
            new=[0]*q
            for i in range(b):
                j=(l-i)%b
                if i>j:
                    continue
                x=old[i]+shift
                if i<j:
                    new[i]=new[(l-i)%q]=x
                elif fixed[i]:
                    new[fixed[i][0]]=x
                else:
                    assert x%2==0
                    new[i]=new[(l-i)%q]=x//2
            assert all(new[i]==new[(l-i)%q] for i in range(q))
            assert all(sum(new[i::b])==old[i]+shift for i in range(b))
            cases+=1
    print("paired cycle extensions",cases,"constant shifts",shifted)

def conditional():
    R=Random(17)
    cases=0
    for B,q,C,s in [(4,8,3,9),(4,16,5,25),(4,8,9,27)]:
        for _ in range(5):
            H=[F(i-(q//B-1-i),1024) for i in range(q//B)]
            L=[F(i-(s//C-1-i),1024) for i in range(s//C)]
            base=[[F(R.randint(-12,12),16) for i in range(9)] for x in range(B*C)]
            for a in range(B*C):
                g=base[a]
                gap=sum(1-abs(u) for u in g)/len(g)
                n=0
                means=[0]*len(g)
                for x in range(a,q*s,B*C):
                    h=H[(x%q)//B]+L[(x%s)//C]
                    z=[u+(1-abs(u))*h/gap for u in g]
                    assert max(map(abs,z))<=1 and sum(z)-sum(g)==h*len(g)
                    n+=1
                    means=[i+j for i,j in zip(means,z)]
                assert means==[n*u for u in g]
                cases+=n
    print("rational channels",cases)

if __name__=="__main__":
    switches()
    sign()
    extend()
    conditional()
