"""Finite concentration and current tests for Part V. The root check
enumerates integer residues directly, without solving for the roots.
Network code uses leaf-path potential loss and rational resistances.
"""
import sys,random,itertools,math
from fractions import Fraction as F

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

def polys(p,limit,rng):
    cases=hits=equality=0
    best=[]
    for e in range(1,7):
        for d in range(1,limit+1):
            P=p**d
            top=0
            for i in range(16):
                low=[rng.randrange(P) for z in range(e)]
                if i<4:
                    roots=[s%i if i else 0 for s in range(e)]
                    def f(x):return math.prod(x-r for r in roots)
                else:
                    def f(x):
                        y=1
                        for z in low:y=(y*x+z)%P
                        return y
                count=sum(f(x)%P==0 for x in range(P))
                cases+=1
                top=max(top,count)
                if not count:continue
                hits+=1
                # Direct expectation bound, truncate the actual finite sum.
                bound=sum(min(F(P,p**l*count),F(1)) for l in range(1,d+1))
                assert d<=e*bound
                equality+=int(d==e*bound)
                if p==3 and d*2>=5*e:assert 9*count<=P
                if p==5 and d*5>=9*e:assert 16*count<=P
            if e==2:best.append(str(F(top,P)))
    print('polynomial',p,cases,'nonempty',hits,'finite bound tight',equality,'max quadratic fractions',best,flush=True)

def pressure(p,b,paired,trial,rng):
    q=p**b
    one=F(1)
    g=F(1,p-1)
    η=F(16,27) if p==3 else F(3,8)
    cap=F(39*p,40)
    nodes={}
    def mate(v):
        neg=(-sum(i*p**j for j,i in enumerate(v)))%p**len(v)
        return tuple(neg//p**j%p for j in range(len(v)))
    def digits(i,k):return tuple(i//p**j%p for j in range(k))
    frontier={(i,) for i in range(1,p)}
    for x in range(0,q,p):
        if paired and 2*x>q:continue
        pos=digits(x,b)
        if paired and x==0:
            s=rng.sample(range(1,(p**2+1)//2),math.ceil(p**2*η/2))
            parts={pos+digits(i,2) for i in s}
        elif trial%5==1:
            parts={pos+(j,) for j in range(math.ceil(p*η))}
            parts.add(pos+(p-1,0,0))
        else:
            k=rng.randrange(3)
            cap0=p**k
            a=rng.randint(math.ceil(cap0*η),cap0)
            parts={pos+digits(i,k) for i in rng.sample(range(cap0),a)}
        frontier.update(parts)
        if paired:frontier.update(map(mate,parts))
    for leaf in frontier:
        for j in range(len(leaf)):
            key=leaf[:j]
            nodes.setdefault(key,set()).add(leaf[:j+1])
    order=sorted(nodes,key=len)
    lengths=dict.fromkeys(frontier,0)
    previous={}
    while True:
        r={i:g+t for i,t in lengths.items()}
        for s in reversed(order):
            r[s]=1/sum(1/(1+r[k]) for k in nodes[s])
        flow={():one}
        for s in order:
            for k in nodes[s]:flow[k]=r[s]*flow[s]/(1+r[k])
            assert flow[s]==sum(flow[k] for k in nodes[s])
        voltage={s:flow[s]*r[s] for s in flow}
        assert all(voltage[i]>=a for i,a in previous.items())
        previous=voltage
        if paired:assert all(flow[s]==flow[mate(s)] for s in flow)
        hot=[s for s in frontier if s[0]==0 and flow[s]*p**len(s)>cap]
        if not hot:break
        # Test a mix of schedules, including just one path per update.
        if trial%3:hot=[max(hot,key=lambda s:flow[s]*p**len(s))]
        if paired:hot=list(set(hot)|set(map(mate,hot)))
        for s in hot:
            lengths[s]+=1
            assert lengths[s]<=p**len(s)
    assert voltage[()]<=g+g*(1/η-1)/q
    assert flow[(0,)]>(F(16,100) if p==3 else F(5,100))
    assert all(voltage[s]<=g/(q*η) for s in voltage if len(s)==b)
    assert all(flow[s]*p**len(s)>1/η for s in frontier if lengths[s])
    assert all(sum(flow[s[:t]] for t in range(1,len(s)+1))+(g+lengths[s])*flow[s]==voltage[()] for s in frontier)
    return sum(lengths.values()),max(lengths.values()),flow[(0,)]
def main(n):
    rng=random.Random(4378219)
    for p in (3,5):
        polys(p,8 if p==3 else 6,rng)
        for paired in (False,True):
            rows=[]
            for i in range(n):
                b=1+i%3 if p==3 else 2
                rows.append(pressure(p,b,paired,i,rng))
            print('network',p,'paired',paired,'cases',n,'extensions',sum(r[0] for r in rows),'longest',max(r[1] for r in rows),'minimum theta',min(r[2] for r in rows),flush=True)
if __name__=='__main__':main(int(sys.argv[1]))
