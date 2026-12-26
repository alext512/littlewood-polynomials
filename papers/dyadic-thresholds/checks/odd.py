"""Independent arithmetic controls for the middle dyadic threshold. CPython 3.11."""
from itertools import product
from random import Random
from functools import cmp_to_key
from fractions import Fraction as F

def scales():
    # log2(p)/phi(p^a), no floating point comparisons.
    primes = [x for x in range(3,30,2) if all(x%j for j in range(2,x))]
    assert [p for p in primes if p**4>2**(p-1)]==[3,5,7,11,13,17]
    a = [(p,p**d,p**(d-1)*(p-1))
         for p,d in [(7,1),(11,1),(13,1),(3,2),(17,1),(2,3),(5,2),(3,3),(7,2)]]
    def compare(x,y):
        return y[0]**x[2]-x[0]**y[2]
    assert [x[1] for x in sorted(a,key=cmp_to_key(compare))[:6]]==[7,11,13,9,17,8]
    print("first missing",*[x[1] for x in a[:6]])

def signed(q,rng,pair):
    a = [rng.randint(-5,5) for i in range(q)]
    if not pair:
        a[0] = -sum(a[1:])
    else:
        a = [x-y for x,y in zip(a,a[::-1])]
    return a

def check_coupling():
    rng = Random(129)
    cases = saturated = 0
    for paired in (False,True):
        for trial in range(12):
            q = 8
            sigma = [1,1,-1,-1]*2
            B = 2**25
            delta = [rng.randrange(-5,6) for i in range(4)]
            if paired:
                delta[2:] = delta[:2][::-1]
            g = [sigma[i]*B+(1 if i<4 else -1)*delta[i%4] for i in range(q)]
            odd = [signed(p,rng,paired) for p in (3,5,7)]
            c = max(sum(map(abs,u)) for u in odd)
            if trial%3==0:
                u = odd[0]
                odd[0] = [c,0,-c]
                c *= 2
            if trial%3==2:
                g[0] += 150
                g[4] -= 150
                g[7] -= 150
                g[3] += 150
                delta[0] += 150
                delta[3] += 150
            y = B+max(max(map(abs,delta)), c)
            d = y-B
            total = [sum(abs(x) for x in u) for u in odd]
            if max(total)==d:
                saturated += 1
            shape = [q]+list(map(len,odd))
            b = [[0]*i for i in shape]
            for t in product(*(range(i) for i in shape)):
                i,*labels = t
                sign = sigma[i]
                gap = y-sign*g[i]
                for r,z,m in zip(labels,odd,total):
                    gap *= F(d-m+2*len(z)*max(0,-sign*z[r]),d)
                f = sign*(y-gap)
                assert abs(f)<=y
                for a,j in zip(b,t):
                    a[j] += f
            P = q*3*5*7
            assert b[0]==[x*P//q for x in g]
            for a,u in zip(b[1:],odd):
                assert a==[P*x for x in u]
            cases += 1
    print("coupled arrays",cases,"at full odd cost",saturated)

def step(a,d=1):
    return [x-a[i-d] for i,x in enumerate(a)]

def nine_member(S,k):
    # Integer primitive projection in Z[X]/(1+X^3+X^6).
    def reduce(a):
        return [v-a[6+i%3] for i,v in enumerate(a)]
    if any(sum(S[r::3]) for r in range(3)):
        return False
    a = reduce(S)
    for _ in range(k+4):
        t,r = divmod(sum(a),3)
        if r:
            return False
        for i in (0,3,6):
            a[i] -= t
        w = []
        z = 0
        for x in a:
            z += x
            w.append(z)
        assert not z
        a = reduce(w)
    return True

def nine():
    hits = 0
    for v in range(3,10):
        k = 2**v-3
        D = 3**((k+1)//6)
        for n in (6,12):
            w = ((1,-1,0) if n==6 else (0,1,-1))
            rows = []
            for signs in product((-1,1),repeat=3):
                S = [D*signs[i%3]*w[i//3] for i in range(9)]
                assert all((S[i]-(n+8-i)//9)%2==0 for i in range(9))
                if nine_member(S,k):
                    assert sum(map(abs,S))==6*D
                    hits += 1
                    if all(S[i]==-S[(n-1-i)%9] for i in range(9)):
                        rows.append(signs)
            assert (1,1,1) in rows
            if D>1:
                assert not nine_member([D//3*w[i//3] for i in range(9)],k)
    print("minimal nine patterns",hits,"schedules",14)

if __name__=="__main__":
    scales()
    check_coupling()
    nine()
