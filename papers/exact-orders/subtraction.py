"""Appendix E (E12). Subtracting the ordinary part before isolating a period."""
from math import comb, factorial


def diff(F, t, b, j):
    return sum((-1)**(t-i)*comb(t,i)*F(j+b*i) for i in range(t+1))


def test(d,h,B,V,j):
    # Integers in units of 1/N. Use V for a stride prime to two and B for the exponent of the difference.
    N=1<<128
    def ordinary(i):
        return i**(h+B)
    def periodic(i):
        return (-1)**i*(N>>d)
    def P(i):
        return ordinary(i)+(N>>d)*sum((-2)**e*comb(i,e) for e in range(d))
    def a(i):
        return ordinary(i)+periodic(i)
    def change(F,j):
        return diff(lambda i:diff(F,h,1,i),B,V,j)
    def Q(j):
        return change(lambda i:P(i)-ordinary(i),j)
    assert (a(j)-P(j))%N==0 and 2*abs(a(j))<N
    altered=change(lambda i:a(i)-ordinary(i),j)
    assert (Q(j)-altered)%N==0
    assert (change(a,j)-Q(j))%N==factorial(h+B)*V**B%N!=0
    assert diff(Q,B,2,j)%N==0
    assert altered==(-2)**(h+B)*periodic(j)


if __name__=="__main__":
    n=0
    for d in (8,11,14):
        for h in (1,2,3):
            for B in (1,2,3):
                for V in (1,3,5):
                    for j in range(10):
                        test(d,h,B,V,j)
                        n+=1
    print("mixed ordinary and alternating rows",n,"without subtraction fails, with subtraction passes")
