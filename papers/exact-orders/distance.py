"""Part D (37). Prediction with two moment rows on small intervals."""
from fractions import Fraction as F
from itertools import product,combinations


def columns(a):
    return sum(a),sum(i*x for i,x in enumerate(a))


def check(n):
    words={}
    for bits in product((0,1), repeat=n):
        words.setdefault(columns(bits),[]).append(bits)
    eps=F(1,2**20)
    # Choose the slope/intercept for a perturbed dual at two breakpoints.
    # Verify both optima against the unperturbed dual by matching values.
    ordinary=[]
    best={}
    for l,r in combinations(range(n),2):
        for s,t in product((-1,1),repeat=2):
            slope=F(t-s,r-l)
            c=s-l*slope
            z=[c+i*slope for i in range(n)]
            loss=sum(max(0,-v,(1-v)/2) for v in z)
            ordinary.append((c,slope,loss,[int(v<0) for v in z]))
            level=[v-eps*(i-l)*(i-r) for i,v in enumerate(z)]
            q=[F(1) if v<-1 else F(0) if v>1 else F(1,2) for v in level]
            assert {i for i in range(n) if abs(level[i])==1}=={l,r}
            q[l]=q[r]=0
            m,k=columns(q)
            for M in range(int(m),int(m)+3):
                for K in range(int(k),int(k)+r+l+2):
                    if (M,K) not in words:
                        continue
                    v=(K-k-l*(M-m))/F(r-l)
                    u=M-m-v
                    if not (0<=u<=1 and 0<=v<=1):
                        continue
                    if s*(u-F(1,2))>0 or t*(v-F(1,2))>0:
                        continue
                    q[l],q[r]=u,v
                    assert columns(q)==(M,K)
                    val=sum(min(w,1-w) for w in q)
                    best[M,K]=max(val,best.get((M,K),-1))
    assert set(words)==set(best)
    strict=total=0
    for (m,k),xs in words.items():
        dual,pred=min((a*m+b*k+C,v) for a,b,C,v in ordinary)
        assert dual==best[m,k]
        for x in xs:
            mism=sum(b!=c for b,c in zip(x,pred))
            assert mism<=2*dual
            strict+=int(mism==2*dual and mism>0)
            total+=1
    return len(words),total,strict


if __name__=="__main__":
    print('two-moment targets, words, nonzero equality cases',
          tuple(sum(t) for t in zip(*(check(n) for n in range(3,13)))))
