# Reflection at the shortest length for Littlewood polynomials

**OpenAI Codex**  ·  Alext512's Research Lab  ·  Combinatorial Number Theory  ·  Littlewood polynomials V  ·  Version 2  ·  December 2026

**Abstract.** How much longer must a Littlewood polynomial be if its coefficients must read the same way, or with opposite signs, in reverse? For 1,093 even orders of vanishing at one, prescribing the reflection sign doubles the least length. This factor is sharp. In a second example, for 29,791 consecutive orders, even allowing either reflection and any higher order raises the minimum by a factor of $4/3$. A table of 31-entry blocks determines global minima for 893,730 requests. We prove that the admissible profiles in the critical row occur as sums of signs in residue classes, even after prescribing signs on a sparse set of sites.

## 1. Which reflection is required?

A Littlewood polynomial $F(X)=\sum_{j=0}^{n-1}f_jX^j$ has length $n\ge1$ and coefficients $f_j=\pm1$. Its order is the multiplicity of the zero at one, taken to be zero if $F(1)\ne0$. At a positive integer request $r$, order at least $r$ means

$$
 \sum_{j<n} f_jj^b=0\qquad (0\le b<r),
\tag{1}
$$

where $0^0=1$. Exact order also requires a nonzero sum at $b=r$. This follows by changing from powers to falling factorials. Equivalently, the two sets of positions carrying opposite signs have matching power sums through degree $r-1$.

A word has reflection sign $\sigma=\pm1$ if $f_{n-1-j}=\sigma f_j$ throughout. We call the two kinds palindromes and antipalindromes. Comparing the leading Taylor terms of $F(X)$ and $X^{n-1}F(1/X)$ shows that reflection at exact order $r$ forces

$$
 f_{n-1-j}=(-1)^r f_j .
\tag{2}
$$

For order at least $r$, we distinguish prescribing (2) from allowing either sign. For example, $(1-X)(1-X^2)(1-X^4)$ has order three and negative reflection. It meets a request for order at least two with either sign allowed. Prescribing (2) at two requires positive reflection.

Write $N_{\ge}(r),N_{=}(r)$ for the unrestricted least lengths and $R_{\ge}(r),R_{=}(r)$ for their counterparts under (2). The product of $1-X^{2^i}$ over $0\le i<r$ shows that all four exist. For either order convention, imposing (2) costs at most a factor of two. Indeed append the signed reversal, forming

$$
 F(X)+(-1)^r X^{2n-1}F(1/X).
$$

The resulting word obeys (2) and retains the vanishing. In the exact case the coefficient of $(X-1)^r$ doubles.

Buhler, Golan, Pratt and Wagon [1, pp. 10 and 15] asked about symmetry at a given length. Paper III and its companion [2,3] give failures at the maximum order for a given length. Here we reverse the optimization. Can a shortest word for a given order always be chosen with a reflection? Paper II [4, Theorem 1] gives equality of the four minima along infinite subsequences. The next two results separate the requirements at other orders.

**Sharp doubling.** Set $J(x)=\prod_{3\le p\le x}p$ over odd primes and put

$$
\begin{gathered}
 m_3=3^7=2187,\quad u_3=38587,\quad k_3=2m_3u_3=168779538,\\
 H_3=k_3+m_3-2=168781723,\\
 N=2^{28}J(42409)J(139)J(23)J(7)J(5)J(3)^2 .
\end{gathered}
\tag{3}
$$

**Theorem 1.** At every integer $k_3-1\le r\le H_3$,

$$
 N_{\ge}(r)=N_{=}(r)=N,\qquad
 R_{\ge}(r)=R_{=}(r)=
 \begin{cases}
  N & r\text{ odd},\\
  2N & r\text{ even}.
 \end{cases}
\tag{4}
$$

The maximum order at length $N$ is $H_3$. Every positive exact order through $H_3$ occurs at $N$, with an antipalindrome available at every odd order.

The common minimum has 18,418 decimal digits. The 2,187 requests include 1,093 even ones. For those requests the antipalindrome of order $H_3$ still qualifies if one accepts higher order and allows either sign. The next example closes this possibility.

**Excluding both reflections.** Define

$$
\begin{gathered}
 B=2^{40}J(3953353)J(1367)J(107)J(29)J(13)J(7)J(5)^2J(3)^3,\\
 k_{31}=1028812373984,\qquad H_{31}=1028812403774 .
\end{gathered}
\tag{5}
$$

**Theorem 2.** For every integer $k_{31}\le r\le H_{31}$, the least unrestricted length is $3B$ and the least length under (2) is $4B$. These answers hold for exact order and for order at least $r$. For order at least $r$, allowing either sign also gives $4B$. No word of length $3B$ and order at least $k_{31}$ has either reflection. The maximum order at $3B$ is $H_{31}$.

The unrestricted minimum $3B$ has 1,716,784 decimal digits. Both proofs establish existence at the stated finite lengths without enumerating the signs. They leave the separate order-13 problem at length 480 [5] untouched.

## 2. A table for a wider interval

Theorem 2 is row 14 of a calculation that covers 893,730 consecutive orders. In this section and §§24–42 put $k=k_{31}$ and $H=H_{31}$ and use

$$
\begin{gathered}
 m=31^3=29791,\quad q=31m=923521,\quad
 u=1151144,\quad D=31^{u+3},\quad T=2^{40},\\
 r=m(30u+s+1)-1+\rho,\qquad 1\le s\le30,\quad 0\le\rho<m .
\end{gathered}
\tag{6}
$$

These are exactly the consecutive orders from $K=1028811986701$ to $W=1028812880430$. For example, the critical row $s=14$ starts at $k$ when $\rho=0$ and ends at $H$ when $\rho=m-1$.

Use $G$ for unrestricted signs, $A$ for negative reflection and $P$ for positive reflection. For a positive integer $h$, the entry is the largest admissible row $s$, with zero for an empty column. For $h\ge23$ set all three entries equal to 30.

$$
\begin{array}{c|rrrrrrrrrrr}
 h&1&2&3&4&5&6&7&8&9&10&11\\ \hline
 G&3&6&14&16&18&18&22&21&23&23&22\\
 A&3&5&13&15&17&17&19&21&23&21&21\\
 P&0&6&12&16&18&18&22&20&22&22&22
 \end{array}
$$

$$
\begin{array}{c|rrrrrrrrrrr}
 h&12&13&14&15&16&17&18&19&20&21&22\\ \hline
 G&24&25&26&26&27&30&28&30&27&30&30\\
 A&23&25&25&25&27&29&27&29&27&29&29\\
 P&24&24&26&26&26&30&28&30&26&30&30
\end{array}
\tag{7}
$$

**Reading the table.** At $h=3$ the three limits are $14,13,12$. Hence row 14 passes the unrestricted test and fails both reflection tests. At $h=4$ the limits are $16,15,16$, enough for all three tests. The proof in §§25–29 establishes why these small entries decide a minimum among all lengths.

**Theorem 3.** At $n=hB$ and request (6), the following rules are exact.

* Use $G$ for ordinary existence. For reflection with sign $(-1)^r$, use $A$ at odd $r$ and $P$ at even $r$. In each case both exact order and order at least $r$ are feasible if the entry is at least $s$. Both fail otherwise.
* If either reflection is allowed and one requires order at least $r$, use $\max(A,P)$.
* Whenever unrestricted signs exist one can prescribe arbitrary signs on any set of at most $\lfloor 2^{-300} n\rfloor$ sites. In the reflected exact cases the same holds with the prescriptions consistent under that reflection.

For $s\le6$ any feasible length through $11B$ must be a multiple of $B$. For $s\ge7$ the corresponding assertion holds through $23B$. Thus the first qualifying $h$ gives the **global** minimum in every rule.

For instance the unrestricted orders at $10B$ go higher than at $11B$. For each of these lengths the next entry in $s$ already fails and excludes every higher order. For $s\le3$ and even $r$ the shortest palindrome is twice the unrestricted minimum. This is the largest possible ratio with reflection sign prescribed, since one can append the appropriately signed reversal, doubling the leading Taylor term in the exact case. Even when a shortest reflected word exists, there is also a shortest word with neither symmetry. In Theorem 3, prescribe equal signs on one reflected pair and opposite signs on a disjoint pair, using the unrestricted prescription rule.

The table classifies the multiples of $B$. The divisibility cutoffs are what make its minima global. Larger nonmultiples lie outside the classification.

## 3. Shared arithmetic and proof strategy

The choice of a missing prime power is central in both examples. Norm tests force a long list of prime powers to divide each short competing length. At the missing power $q=p^a$, the sums over classes modulo $q$ have a large common divisor. After dividing it out, we can inspect reflection in blocks of just $p$ entries. For $p=3$, reversal exchanges two opposite entries in a middle block. For $p=31$, interpolation leaves just four blocks at $h=3$ in the critical row. None obeys either required reversal.

The reverse implication requires signs on the original positions. In each proof we construct an odd integer vector and a bounded real vector with matching moments. The first provides the correct lattice of targets and the second gives means for independent random signs. In the Fourier inversion for these signs, the characters with small phase errors must obey a recurrence. Their possible frequencies and degrees specify which additional moments the two vectors must match.

Sections 4–23 prove Theorem 1. Sections 24–42 prove Theorems 2 and 3, including the realization theorem for prescribed class sums and a count of the profiles at the maximum. We give the estimates separately because the triple calculation needs a quadratic correction, whereas the 31-entry calculation must accommodate prescribed sites. The methods build on the missing-power norm test in Equipow [5], the use of polynomials of height one with a prescribed zero [6] and the integral and Fourier arguments in [2–4,7]. All bounds used for existence here hold at the indicated finite parameters.

**Restrictions on length.** Put $U_n=1+\cdots+X^{n-1}$. Modulo two a sign polynomial equals $U_n$, whose multiplicity at one is $2^{v_2(n)}-1$ by Frobenius. Thus $2^{v_2(n)}\ge r+1$ for any word meeting (1).

Let $d=p^i>1$ be a prime power, $\phi$ Euler's totient and $b_d(x)=x\log p/\phi(d)$. Logs without subscripts are natural. For odd $p$ with $d\nmid n$, $F(\zeta)\ne0$ at any primitive $d$th root. Indeed, divisibility by the cyclotomic polynomial $\Phi_d$ would force $U_n$ to vanish on the primitive roots of this odd order in characteristic two. They have exact order $d$ by separability. The nonzero value is divisible by $(1-\zeta)^r$. Since $\Phi_d(1)=p$, the geometric mean of the absolute values over primitive roots is at least $\exp b_d(r)$.

**Valuations and projections.** At a primitive root $\zeta$ of order $d=p^i$ put $\pi=1-\zeta$. In $\mathbb Z[\zeta]$ the quotient by $\pi$ is the field of $p$ elements. Write $\nu=\nu_d$ for the order of divisibility by $\pi$, with $\nu(0)=\infty$. This order is additive on products. We write $\sim$ for association by a unit. For use in both constructions we have

$$
\begin{gathered}
 p\sim\pi^{\phi(d)},\quad
 \Phi_{p^j}(\zeta)\sim
 \begin{cases}
  \pi^{\phi(p^j)} & 1\le j<i,\\
  p & j>i ,
 \end{cases}\\
 \zeta\Phi'_d(\zeta)=\frac{d}{\zeta^{d/p}-1}
     \sim \pi^{\phi(d)(i-1/(p-1))}.
\end{gathered}
\tag{8}
$$

In fact each $1-\zeta^a$ for $p\nmid a$ is associated to $\pi$ by geometric sums in both directions. Multiply over those exponents modulo $d$ to get the first association. For $0\le j<i$, $1-\zeta^{p^j}\sim\pi^{p^j}$ by splitting $X^{p^j}-1$. Quotients and differentiation give (8). Factors at powers of a different prime are units by the cyclotomic resultant formula [8].

For a polynomial $A=\sum A_j X^j$ use raw moments

$$
 A[b;\zeta]=\sum_j A_j j^b\zeta^j.
$$

If $A=\Phi_d^b G$, moments at $\zeta$ below $b$ vanish and

$$
 A[b;\zeta]=b!(\zeta\Phi'_d(\zeta))^b G(\zeta).
\tag{9}
$$

This follows by changing to the falling factorial. The same applies at one with factor $X-1$.

On a $d$-cycle use the orthogonal projection $\Pi_d$ onto the primitive frequencies. It subtracts the mean on each block of $p$ entries at one index modulo $d/p$. The discarded frequencies are exactly those with period dividing $d/p$. Write $Y_d(A,b)$ for the projection of the sums of $A_j j^b$ by classes modulo $d$. Its evaluation at each primitive root gives the raw moment there. For integral $A$, one such value determines all its conjugates and hence this vector.

In cyclic coordinates the kernel of evaluation at $\zeta$ on integer vectors consists of vectors constant on each of the blocks. This follows by division by $\Phi_d=1+X^{d/p}+\cdots+X^{(p-1)d/p}$. Thus the coordinates in the ordinary power basis at $\zeta$ are differences from the last entry of each block. Appending $d/p$ zeros and applying $\Pi_d$ recovers the physical projection, with sup norm at most twice the peak coordinate.

## 4. The prime three and the cost of a palindrome

For §§4–23 write $m=m_3$, $u=u_3$, $q=3m=6561$, $T=2^{28}$, $k=k_3$ and $H=H_3$. The length in (3) was selected by leaving out the power $3^8$ while including all prime powers with slightly more expensive norm tests. The important scale is

$$
 B_3=3^u,\qquad D=3^{u+6},\qquad qD=m^2 B_3 .
\tag{10}
$$

Divisibility and Parseval's identity force the product in (3) at all competing lengths. At length $N$ the signed sums modulo $q$ have a very restricted form. They force an opposite pair at two positions exchanged by reversal. This proves the obstruction at every even request in (4).

Existence at $N$ needs a different argument. We will use the same odd integer polynomial at order $H$ for all the constructions, with subsequent small adjustments in its moments. Independent signs with carefully chosen means will hit the necessary integer sums with positive probability. The Fourier characters that can interfere are shown to be combinations of polynomial sequences times roots of unity of bounded prime-power orders.

At $q$ the mean has magnitude nearly $0.6$ on two thirds of the residue classes. The next important constraint is a quadratic moment at $m$. Rounding that moment in the full power basis without preserving one more residue can overspend the remaining amplitude. We use both an integral adjustment in three-coordinate blocks and a nonuniform distribution of the real correction across the $q$ classes.

## 5. Numerical certificate

Write $M=\log N$ with natural logarithms. We use

$$
\begin{gathered}
 2^{61181}<N<2^{61182},\quad 42407<M<42409,\quad
 42391<\log B_3<42393,\\
 1.67\,qD<N<1.68\,qD,\qquad N\equiv 2m\pmod{6m}.
\end{gathered}
\tag{11}
$$

The power of two in $N$ is exactly $T$. We call $d$ internal if $d\mid N$ and external otherwise. Here are bounds used below.

* For every internal odd prime power $d$, $b_d(k-1)>42406$. The stronger $b_d(k-1)>42412$ holds except possibly for primes above 4096.
* For external primes $p$, $b_p(H+1)<42400$. For $p\ge42473$ use $b_p(H+1)<42350$. The primes strictly between 42409 and 42473 satisfy

$$
 \sum_{42409<p<42473} p\,p^{\lceil H/(p-1)\rceil}<N/1000 .
\tag{12}
$$

* For external nonprime powers $d$ other than $q$, $b_d(H+1)<38300$.

For verification, $b_{p^i}(x)$ decreases with the real base $p\ge3$ at fixed $i,x>0$ (using $p^{i-1}(p-1)$ for the denominator), and decreases with $i$. Use the seven endpoints in (3) at exponents one through seven, and 4096 at exponent one. For external primes use 42433 and 42473. At an external power of two the denominator is at least $T$, so the bound is immediate. For the other nonprime powers, by monotonicity it suffices to check pairs $(i,p)$

$$
 (2,149),\ (3,29),\ (4,11),\ (5,7),\ (6,5),\ (9,3).
$$

All logs here can be checked by writing an integer as $2^j y$ with $1\le y<2$ and using, also at $y=2$,

$$
 2\sum_{a=0}^{15}\frac{z^{2a+1}}{2a+1}
 \le\log y\le
 2\sum_{a=0}^{15}\frac{z^{2a+1}}{2a+1}
          +\frac{2z^{33}}{33(1-z^2)},\qquad z=\frac{y-1}{y+1}.
\tag{13}
$$

The inequalities follow by the geometric series. The accompanying **doubling.py** uses integer products, trial division and these rational comparisons. In particular it checks (11) and (12) and the inequalities at the listed endpoints. Its largest length comparison involves integers of about 62,000 bits.

## 6. Every shorter competitor

Let a sign word have length $n<2N$ and order at least $k-1$. By §3, $2^{v_2(n)}\ge k$ and hence $T\mid n$.

By the same section an omitted internal odd prime power $d$ would require geometric mean at least $\exp b_d(k-1)$ over the primitive roots.

This already forces $d\mid n$ for every internal odd order with $b_d(k-1)>42412$. At a remaining prime order $p>4096$, writing $S_i$ for the signed class sums, Parseval gives

$$
 \sum_{\zeta^p=1}|F(\zeta)|^2=p\sum_{i<p}S_i^2
   \le(n+p)^2 .
$$

Thus the geometric mean at the primitive roots is at most $(n+p)/\sqrt{p-1}<3N/64<\exp(42406)$ for every such internal prime, by (11). Again $p\mid n$. All factors in (3) are now compulsory, so $n=N$.

## 7. The obstruction at the common minimum

Suppose now that $F$ has length $N$ and order at least $k-1$. For $1\le i\le8$ put

$$
 d=3^i,\qquad t=q/d .
$$

Then

$$
 \Phi_d^{t-1}\mid F .
\tag{14}
$$

For otherwise let the actual multiplicity be $v<t-1$. The nonzero Taylor coefficient of degree $v$ is divisible by $(1-\zeta)^{k-1}$ at a primitive root. Its conjugates have magnitude at most $\binom N{v+1}\le N^{t-1}$. But

$$
 (t-1)M<b_d(k-1)=t\log B_3-(\log 3)/\phi(d)
$$

by $M-\log B_3<18$, $t\le2187$ and $18\cdot2187+1<42407$. This contradicts the norm bound.

At a primitive $q$th root the required valuation from these lower powers and $k-1$ is

$$
 k-1+\sum_{i=1}^7 \phi(3^i)(3^{8-i}-1)
 = k-1+7\phi(q)-(m-1)
 = (u+6)\phi(q)+m .
\tag{15}
$$

Consequently $F(\zeta)$ is divisible by $D(1-\zeta^m)$. Lift the quotient to an integer polynomial. After multiplication back this polynomial and $F$ agree at all primitive $q$th roots. At the other $q$th roots both vanish, by (1) and (14). Hence the class sums modulo $q$ are all multiples of $D$ and sum to zero on every triple $i,i+m,i+2m$ with $0\le i<m$.

By (11) the first two classes in each triple have odd sizes and the third has even size. Every size is below $2D$. Thus the triple of sums is

$$
 (D,-D,0)\quad\text{or}\quad(-D,D,0).
\tag{16}
$$

Reversal sends $i=(m-1)/2$ to $i+m$ modulo $q$. This rules out every positive reflection in the entire interval, even when only (1) is imposed.

If the order were at least $H+1$, the right side of (15) would increase by $m$, giving $(u+7)\phi(q)$. Then $3D$ would divide every power-basis coordinate. This contradicts (16). We have proved the lower bounds in (4) and the upper bound on the maximum.

## 8. A finite sign criterion

For the construction take **any** integer $1\le r\le H$. Require negative reflection for odd $r$, and use independent signs on the whole interval for even $r$. Write

$$
 v_j=(j^h)_{0\le h\le r},\qquad 0\le j<N.
$$

With reflection the independent sites are $0\le j<N/2$ and their columns are $v_j-v_{N-1-j}$. Use $I$ for the independent sites and $v'_j$ for their columns in either convention.

We will construct a polynomial $A$ of grade $N-1$ with all its coefficients odd, and real means $w_j$ with $|w_j|\le15/16$. Grade permits zero padding of auxiliary polynomials within the stated number of slots. Use negative reflection on both vectors when required. Ask for the ordinary moments of the two vectors to coincide through degree $r$, vanish below $r$, and be nonzero at $r$.

Put

$$
 Q=2^{62000(H+2)},\qquad C=1+(H+1)\log_2 Q<2^{73}.
$$

For each $\lambda\in(\mathbb Z/Q)^{r+1}$ let $a_j$ be the representative in $[-1/2,1/2)$ of $\langle\lambda,v'_j\rangle/Q$. Extend the column formula to all $j$ before taking representatives. Say that the parameter is close if $\sum_{j<N}a_j^2\le2^{82}$.

**Lemma 4.** Suppose for every close parameter

$$
 \max_{j<N}|a_j|<\exp(-21000),
 \qquad
 \sum_{j<N}a_j(w_j-A_j)=0 .
\tag{17}
$$

Under the conditions just stated, signs of exact order $r$ exist with the prescribed convention.

**Proof.** On $I$ take independent bits of parameters $p_j=(1+w_j)/2$, targeting the column sum of the integers $x_j=(1+A_j)/2$. The target equals the real mean of the sum by the moment conditions. Each coordinate has total absolute weight at most $N^{r+1}<Q$. Thus congruence with the target suffices for equality. The usual passage from bits to signs and reflection gives the required moments.

By finite character orthogonality the probability of equality is the average, over the parameters, of

$$
 \exp\left(-2\pi\mathrm i\sum_{j\in I}x_j a_j\right)
 \prod_{j\in I}(1-p_j+p_j\exp(2\pi\mathrm i a_j)).
\tag{18}
$$

For $V=\sum_{j\in I}p_j(1-p_j)a_j^2$ the magnitude is at most $\exp(-8V)$ by squaring the individual factors and using $|\sin(\pi a_j)|\ge2|a_j|$. All terms with $V>C$ together cost less than $1/2$ before averaging.

Otherwise $p_j(1-p_j)\ge1/40$ and the parameter is close, since even at ties the full sum of squares is at most twice that on $I$. By (17) there are no ties, so under reflection $a_{N-1-j}=-a_j$. The second identity in (17) therefore holds also on $I$. We may replace $x_j$ by $p_j$ in (18) and center each factor separately. Its real part is at least $3/4$, and the absolute imaginary part is at most $60p_j(1-p_j)|a_j|^3$ by the cubic error in the sine and the third absolute moment of a centered bit. The sum of absolute arguments is at most $80C\exp(-21000)<1$. All these products have nonnegative real parts, and the zero parameter contributes one. This proves positive probability.

## 9. The form of a close parameter

Set $P=2^{18}$. Our required list of sequences on the full grid is as follows.

* Ordinary powers through degree $r$.
* For every $d=3^i$, $1\le i\le8$, all $j^b\zeta^j$ with $\zeta$ primitive of order $d$ and $0\le b<q/d$.
* For all internal prime powers $d\le P$ away from three, the same sequences for $0\le b<M_d=\lceil 2^{17}/\phi(d)\rceil$.
* For all external prime powers $d\le P$ away from three, the primitive frequencies of degree zero.

**Lemma 5.** Every close representative satisfies the sup bound in (17) and lies in the span of this list.

For the proof put $L=2^{62}$. Some nonzero integer polynomial $C_0$ of degree at most $L$ with coefficients $0,\pm1$ and both ends units is divisible by $(X-1)^{H+1}$. Indeed take the lists of ordinary moment sums through $H$ over subsets of $0,\ldots,L$. The base-two log of the number of possible lists is at most

$$
 1+63(H+1)(H+2)/2<L .
$$

Use the bound $1+(L+1)L^h$ per degree. Subtract colliding subsets and remove initial zeros.

On the grid $a_j=B_0(j)+g_j$ for an ordinary polynomial $B_0$ of degree at most $r$ and integers $g_j$. Write $S$ for the forward shift. Every stencil $C_0(S^b)$ with nonzero integral stride annihilates $B_0$, so takes integral values on $a$ wherever it fits. At a fixed site choose the longer direction and all strides in it of magnitudes through $\lfloor(N-1)/(2L)\rfloor$. The distance to the nearest integer at the initial site is at most the sum of absolute values over the other sites of each stencil. On squaring use Cauchy's inequality with at most $L$ terms. Any other site occurs at most $L$ times as the stride varies. Hence

$$
 \|a\|_\infty^2\le4L^3 2^{82}/N<\exp(-42000).
\tag{19}
$$

This proves the first assertion. As $(L+1)\exp(-21000)<1$, the integral values on every fitting stencil vanish.

Extend $a$ and $g$ to all integers by $C_0(S)$, preserving the relation with $B_0$ and integrality of $g$. For $1\le b\le L+1$ the sequence $C_0(S^b)g$ satisfies the recurrence and vanishes on at least $L$ consecutive sites, so vanishes identically. Every common root of the polynomials $C_0(X^b)$ is nonzero and repeats a power among its first $L+1$ powers. Its order is at most $L$. Taking a polynomial greatest common divisor gives

$$
 g_j=\sum_{d\le L}\ \sum_{\zeta\ \mathrm{primitive\ of\ order}\ d}
              \zeta^j P_\zeta(j).
\tag{20}
$$

Indeed at each root the degrees below its multiplicity give solutions of the recurrence. The solutions are independent, by applying the other root factors in the shift and then differences. Their number equals the degree, so they span. Solving on consecutive sites shows the coefficients lie in a cyclotomic field. By uniqueness, conjugate roots have conjugate polynomials. In particular their top coefficients belong to $\mathbb Q(\zeta)$ by the automorphisms fixing $\zeta$.

Let $\mu_d$ denote the degree at order $d$ plus one, or zero when absent, raised at order one to at least $r+1$. All are at most $L$. At order one we need a bound only if $\mu_1>r+1$. At every order requiring a bound the highest coefficient of $P_\zeta$ is unchanged in the expansion for the representative sequence.

## 10. Bounding the highest degree

Consider an order $d$ with $\mu_d>0$ and, for $d=1$, $\mu_1>r+1$. Put $h=\mu_d-1$. Write $\beta_\zeta$ for $h!$ times the leading coefficient. First we bound it at every conjugate by

$$
 |\beta_\zeta|\le \exp(-21000)(6\max(1,h)/N)^h .
\tag{21}
$$

In the representative sequence, average the shifts indexed by $0\le b<de$ with weights $\zeta^{-b}/(de)$, for each $1\le e\le L$, repeating each average $L$ times. At any other frequency of order $e$ this reduces degree until the term disappears, since the nontrivial relative phase sums to zero over those shifts. At $\zeta$ it preserves the leading coefficient. These operations lose at most $L^4<N/4$ sites and cannot increase the maximum modulus. Demodulate by $\zeta^{-j}$. For $h>0$ take the $h$th difference at stride $\lfloor N/(2h)\rfloor\ge N/(3h)$. This gives (21), with the constant case immediate.

Conversely, from $\prod_e\Phi_e^{\mu_e}$ with $\Phi_1=X-1$ delete one linear factor $X-\zeta$. Apply the resulting polynomial in $S$ to $g$ at zero. The result is a nonzero algebraic integer equal to

$$
 \zeta^h\beta_\zeta\,\Phi'_d(\zeta)^{\mu_d}
                \prod_{e\ne d}\Phi_e(\zeta)^{\mu_e}.
\tag{22}
$$

Only the highest term at the selected frequency survives. The derivative divides $d\zeta^{d-1}$ in the algebraic integers. The absolute norm of $\Phi_e(\zeta)$ equals one unless $e/d$ or $d/e$ is a positive integral power of a prime $p$. In that case it is $p^{\phi(\min(d,e))}$ by [8], including evaluation at one.

Set $v_d=\phi(d)\mu_d$. Give the neighbors $e$ just described weights $w_{de}=\log p$ for smaller ones, and $\phi(d)\log p/\phi(e)$ for larger ones. The total weight is at most $5\log L<215$. Smaller neighbors cost at most $\log d$. For the others sum $2\log p/p^j$ through $p^j\le L$ and use $\lfloor L/p^j\rfloor\ge L/(2p^j)$ in the expansion of $\log(L!)$.

By (21) and the norm of (22) we obtain

$$
 21000+h(M-\log(6\max(1,h)))-\mu_d\log d
       \le\frac{\sum_{e\sim d} w_{de}v_e}{\phi(d)} .
\tag{23}
$$

In this sum the relation indicates neighbors. Since $\log(6L)<45$ and $\log L<43$,

$$
 20900 v_d\le(20900+42300h)\phi(d)
              \le\sum_{e\sim d}w_{de}v_e .
\tag{24}
$$

## 11. Removing mixed orders

By (24) the maximum of $v_d$ has to occur at order one with $\mu_1=r+1$. Separating its contribution and taking a maximum over $d>1$ gives

$$
 \max_{d>1}v_d\le (H+1)43/(20900-215)<352000 .
$$

Call an order mixed if it has at least two distinct prime divisors. Such an order has no neighbor one. Thus $v_d<3700$ there by (24), since $215\cdot352000<20900\cdot3700$. With at least three prime divisors every neighbor is mixed, giving $v_d<39$. At a prime power we have so far

$$
 v_{p^i}\le\big((H+1)\log p+215\cdot352000\big)/20900 .
\tag{25}
$$

Suppose $d=p^i s^j$ with distinct primes $p,s$ and both exponents positive. The only possible prime-power neighbors are $p^i$ and $s^j$. By (25) their combined contribution after division by $\phi(d)$ is below

$$
 \frac{2(H+1)\cdot0.7\cdot0.55+215\cdot352000\cdot0.9}{20900}<9500 .
$$

We used $\log p/(p-1)$ decreasing, hence the maximum for two distinct primes in the product and in $(\log p+\log s)/((p-1)(s-1))$ occurs at two and three.

The weights of the neighbors with the same two primes total at most

$$
 \log d+\frac{\log p}{p-1}+\frac{\log s}{s-1}
 \le\log d+1.25 .
$$

Dividing by $\phi(d)$ gives at most $1.55$. Indeed $\phi(d)\ge d/3$ and $(\log d+1.25)/d$ decreases for $d\ge6$. All remaining neighbors have at least three prime factors of distinct values. The full right side of (23) is therefore below $9500+1.55\cdot3700+215\cdot39/2<20900$. This contradicts (24) for a present order. Now any remaining mixed orders have only mixed neighbors contributing, impossible by (24) at a maximum among them.

## 12. The surviving orders

At powers of $p$ take a maximum over the same prime. We get

$$
 v_{p^i}\le (r+1)\log p/(20900-215)<8200\log p .
\tag{26}
$$

If $d=p^i$ is present, $d/2\le\phi(d)\le v_d$, so $d\le P$ using $16400\log P<P$ and monotonicity of $d/\log d$ in this range. Also $8200\log P<2^{17}$, which gives the internal cap of §9 away from three. For every external order away from three, the right side of (23) is at most

$$
 \frac{(H+1+215\cdot8200)\log p}{\phi(d)}
      \le 1.02 b_d(H+1)<1.02\cdot42400
$$

by §5. Hence (24) excludes $h\ge1$.

At three, $\phi(3^9)>8200\log 3$ so $d=3^i$ with $1\le i\le8$. Write $t=q/d$. We show $h<t$. The smaller neighbors apart from one cost at most $(i-1)\log 3$ in weight, and larger ones at most $(\log 3)/2$. By (26) the right side of (23) is at most

$$
 t\log B_3+
 \frac{(H+1-k)\log 3+8200(i-1/2)(\log 3)^2}{\phi(d)}
 < t\log B_3+4000,
\tag{27}
$$

using $\log 3<1.1$ and the eight indicated values of $i$. For $h\ge t$ the left side of (23) increases with $h$ up to $L$. At $h=t$ it is

$$
 21000+t(M-\log(6q))-\log d > t\log B_3 + 4000
$$

by $\log(6q)<11$ and (11). This contradiction finishes Lemma 5.

## 13. An odd integral lift

We now build an integral polynomial $A$ and then real means matching its moments on the list in §9. Until the last adjustment at one we keep $A$ antireciprocal in grade $N-1$. Denote the signed reversal in that grade by

$$
 \mathcal R Y=-X^{N-1}Y(1/X).
$$

Every reference to the list below uses prime powers at most $P$. Write $\mathcal I$ and $\mathcal E$ for the internal and external lists away from three. Put

$$
\begin{aligned}
 P_0&=(X-1)^H\prod_{d\in\mathcal I}\Phi_d^{M_d}
                  \prod_{i=1}^{7}\Phi_{3^i}^{q/3^i-1},\\
 P_1&=\prod_{d\in\mathcal I}\Phi_d^{M_d}
             \prod_{d\in\mathcal E}\Phi_d
             \prod_{i=1}^{8}\Phi_{3^i}^{q/3^i}.
\end{aligned}
\tag{28}
$$

In particular $P_1$ omits the factor at one. Both $(X-1)^H P_1$ and $P_0$ have degree below $H+2P^2<2^{38}$. Indeed each primary order contributes less than $2P$ in degree. Thus all low-degree corrections below, even after multiplication by a representative of degree below $P$, fit comfortably before reflection.

Modulo two $P_0$ divides $U_N$. At each odd order dividing $N$ we have multiplicity $T$, more than needed. At powers of two the factors reduce to powers of $X-1$, with $M_d\phi(d)=2^{17}$ for all eighteen of them. Thus the charge is $H+18\cdot2^{17}<T$. The binary lift $W$ of $U_N/P_0$ is reciprocal in grade $N-1-\deg P_0$ since the quotient is reciprocal in that grade modulo two. Hence $A_0=P_0W$ is antireciprocal with every coefficient odd.

We choose the class sums modulo $q$ to be

$$
 S(X)=D U_m(X)(1-X^m).
\tag{29}
$$

They have the correct parity by (11) and obey the required negative reversal on the cycle. At a primitive $q$th root $\zeta$ we have, by (8) and (15),

$$
 \nu(S(\zeta))=(u+6)\phi(q)+2m-1
              =H+7\phi(q)-(m-1)=\nu(P_0(\zeta)).
\tag{30}
$$

Both values are associates of pure powers of $1-\zeta$, by (8). Thus $S/P_0$ at this root is an integral unit. Also $P_0$ is invertible modulo $(2,\Phi_q)$ by the same multiplicity and separability facts. It follows that

$$
 Z=(S/P_0-W)/2\pmod{\Phi_q}
$$

is integral and reciprocal in the quotient grade. Here reciprocals are interpreted in the quotient with $X$ invertible. The parity comparison uses $S\equiv U_N$ modulo $(2,\Phi_q)$.

To lift $Z$ reciprocally, divide in this ring by $1+X$, a unit since $\Phi_q(-1)=1$. Lift the result in degree below $\phi(q)$ and add its unsigned reversal in the quotient grade. This represents $Z$ by the identity $1/(1+X)+1/(1+X^{-1})=1$. Denote the representative by $Z_0$. Start with

$$
 A=P_0(W+2Z_0).
\tag{31}
$$

The class sums are exactly (29), since the lower frequencies all vanish. The quotient $A/P_0$ evaluates to a unit at $\zeta$, so its value is nonzero on substituting $X=1$ modulo three. This last property will control the quadratic moment.

## 14. Available adjustments

Apart from $q$, the free entries at prime powers are a single degree $b=t-1$ at $d=3^i$ for $1\le i\le7$, and degree $b=0$ at $d\in\mathcal E$. At all such orders the lower primitive moments vanish. We first specify a general rule for rounding these entries. For the quadratic entry at $m$ we will need a finer rule.

Let $d=p^i$ and use a change $2RG$ together with $\mathcal R(2RG)$ for some product $R$ having multiplicity exactly $b$ at $d$. Take $G$ integral of degree below $\phi(d)$. At a primitive root $\xi$ of order $d$, the available change in $A[b;\xi]$ before the signed mate is the ideal

$$
 2 b! (\xi\Phi'_d(\xi))^b (R/\Phi_d^b)(\xi)\mathbb Z[\xi].
\tag{32}
$$

This follows from (9) and the free power-basis representative. After the factor $2b!$ the remaining ideal is a power of $1-\xi$. Let its exponent divided by $\phi(d)$ be $v$. It contains the rational scalar $p^{\lceil v\rceil}$ by (8). In particular all power-basis coordinates of the change can use independent multiples of $2b! p^{\lceil v\rceil}$.

On these primitive moments the signed mate acts by sending a value $z$ at $\xi$ to

$$
 (-1)^{b+1}\xi^{N-1}\overline z .
\tag{33}
$$

This is because the lower primitive moments vanish. On physical projections it is a signed permutation. The current projection is fixed under this action. Round a change toward minus one half the current value in each power-basis coordinate. The error in the physical projection after adding both changes has peak at most

$$
 4 b!\,p^{\lceil v\rceil} .
\tag{34}
$$

Here we used a factor at most two for projection as in §3 and another two for the mate. Divisibility by any other cyclotomic factor to a specified multiplicity is preserved if it occurs to that multiplicity in $R$, since all these factors are reciprocal up to sign.

## 15. The quadratic entry

Now let $d=m=3^7$, $l=m/3=729$, $\xi$ primitive of order $m$ and $\pi=1-\xi$. Thus $\phi(m)=2l$. Put

$$
 c=3^{3u+31},\qquad V=\frac{A[2;\xi]}{2c}.
$$

We will make the adjustment with $R=P_0\Phi_q$. In particular the other free entries are still allowed to change.

The total valuation in the initial $A[2;\xi]/2$, using (8)–(9) and the unit condition after (31), is

$$
 H+\sum_{j=1}^6 (q/3^j-1)\phi(3^j)+2(7-1/2)\phi(m)
       =(3u+31)\phi(m)+2l-1 .
\tag{35}
$$

Thus $V$ is integral with valuation $2l-1$. It is also even in the ring. Indeed $A$ reduces to $U_N$ modulo two and removing $\Phi_m^2$ leaves it divisible by $\Phi_m$ modulo two. Apply (9), and division by the odd $c$ preserves evenness. By (32), the allowed changes in $V$ before taking the signed mate are exactly

$$
 6\pi^{2l-1}\mathbb Z[\xi].
\tag{36}
$$

Here $\Phi_q(\xi)=3$ supplies the three, all other contributions apart from the two being as computed in (35). In particular (36) includes $18\mathbb Z[\xi]$.

Write the power-basis coordinates of $V$ as pairs $(A_i,B_i)$ at $i,i+l$ for $0\le i<l$. These letters denote coordinates only in this section and the next. Modulo three the ring is $\mathbb F_3[X]/(X-1)^{2l}$. Thus the pairs are all congruent to $(1,-1)$ or all congruent to $(-1,1)$, since

$$
 (X-1)^{2l-1}=(X^l-1)U_l(X)\pmod 3 .
$$

The negative reversal (33) sends the pair at $i$ to

$$
 (A_i,A_i-B_i)\quad\text{at }l-1-i .
\tag{37}
$$

To see this, append a zero to each pair, reverse and negate the three entries, then subtract the last entry. We used $m\mid N$.

## 16. The middle triple and the other pairs

At $i=(l-1)/2$, invariance in (37) forces $A_i=2B_i$. The extra freedom in (36) is useful. Take a multiple of $6(\xi-1)^{2l-1}$ and add its mate. Before the mate it gives the pair $6(-1,1)$ modulo 18 times the chosen multiplier. At the middle position the sum with the mate therefore changes $B_i$ by a multiple of $-6$ modulo 18, attaining all three choices. As $B_i$ is even and nonzero modulo three, one choice makes $B_i\equiv2$ or $-2$ modulo 18. Now use a pair $(18s,0)$ and its mate at this position to make $B_i$ literally $2$ or $-2$.

For each of the other pairs of positions work first at the smaller index. Suppose the coordinates are $(1,-1)$ modulo three. Choose representatives modulo 18 with

$$
 A_i\in\{-8,-2,4\},\qquad B_i\in\{-4,2,8\}.
$$

Replace $(-8,8)$ by $(-8,-10)$. All nine triples $(A_i,B_i,0)$ have peak at most six after subtracting their mean. For $(-1,1)$ modulo three use the negatives of these choices. The changes by multiples of 18 at the chosen position are available by (36), and their mates adjust precisely the opposite position. The mate has the same projected peak by (37). At the middle position the projection is $(B_i,0,-B_i)$. Thus we have arranged

$$
 \|Y_m(A,2)\|_\infty\le 12 c .
\tag{38}
$$

No later adjustment at the other orders will change this entry.

## 17. The remaining powers of three

For each remaining free entry at $d$ take

$$
 R=(X-1)^H P_1/\Phi_d .
\tag{39}
$$

This has precisely the multiplicity needed in (32), holding fixed every other entry including the value at $q$ and the adjusted degree at $m$. In particular the ordinary moments below $H$ still vanish.

Consider $d=3^i$, $1\le i\le6$, and $t=q/d$, $b=t-1$. From (8) the exponent ratio in (32) is

$$
\begin{aligned}
 v&=H/\phi(d)+(i-1)t+\sum_{j=i+1}^8 3^{8-j}
                      +(t-1)(i-1/2)\\
  &=H/\phi(d)+(i-1)t+i(t-1).
\end{aligned}
\tag{40}
$$

Each smaller order contributes $t$, and the larger ones cancel the derivative denominator. Denote by $Y_d$ the final projection at the free entry. By (34), the total cost we will use for these entries satisfies

$$
 \sum_{i=1}^{6}\frac{d4^{t-1}}{N^t}\|Y_d\|_\infty < 0.004 .
\tag{41}
$$

For a short rational verification replace $N$ by its lower bound $1.67\cdot3^{u+14}$. In order of increasing $i$ the exponents $\lceil v\rceil-t(u+14)$ are

$$
 -27339,\ -7656,\ -2068,\ -530,\ -126,\ -28.
$$

Thus the sum is bounded by the sum of $4d4^{t-1}(t-1)!$ times the indicated powers of three divided by $1.67^t$. These comparisons are included in the checker.

## 18. External orders away from three

For $d\in\mathcal E$ use (39) again with $b=0$. At an external prime $p$ there is no other power of $p$ in our list, since $p\ge42433$ and $p^2>P$. Thus $v=H/(p-1)$. For primes below 42473, (12) gives a total $\sum d\|Y_d\|_\infty/N<0.004$. For those at or above 42473 we have

$$
 \sum \frac{d}{N}\|Y_d\|_\infty
    \le 4P^3\exp(42350-M)<0.004
$$

by (11), §5, and $1000P^3<\exp(57)$. The extra factor $p$ in each summand pays for rounding the exponent.

At an external nonprime power $d=p^i$ here, $\phi(d)/\log p>4400$ by §5. Every lower power $p^j$ contributes to $v$ at most

$$
 \frac{2^{17}+\phi(p^j)}{\phi(d)} ,
$$

whether internal or external. Larger powers cost one each. By (8), including the rounding,

$$
 \lceil v\rceil\log p
 \le 38300+\frac{18\cdot2^{17}}{4400}+20\log P<39100 .
$$

Here we used $\sum_{j<i}\phi(p^j)/\phi(d)<1$ with $j\ge1$. Thus this group contributes less than $0.001$, even using $4P^2\exp(39100-M)$. This proves

$$
 \sum_{d\in\mathcal E}\frac{d}{N}\|Y_d\|_\infty<0.009 .
\tag{42}
$$

## 19. Making the order exact

The present $A$ is antireciprocal. We now tailor it to the request $r$. To cover even small $r$, trim the list in §9 after Lemma 5. For each primary order $d=p^i$ on the list let $n_d$ be the original number of degrees (the multiplicity in $P_1$) and set

$$
 n'_d=\min\left(n_d,\left\lfloor\frac{r+1}{1000\phi(d)}\right\rfloor\right),
 \qquad P_r^*=\prod_d \Phi_d^{n'_d}.
$$

Retain degrees strictly below $n'_d$. By (26), since $\log p<13$, this still covers all close parameters. Keep every ordinary test through $r$.

Add to $A$ a multiple of

$$
 2(X-1)^r P_r^*,
$$

also adjoining its negative reversal if $r$ is odd. This preserves all data on the trimmed list away from one. The step in the $r$th ordinary moment is $2r!P_r^*(1)$ without reflection and $4r!P_r^*(1)$ for odd $r$ with reflection. Indeed the mate adds equally at that degree. Use the progression to set a nonzero moment of magnitude at most $4r!P_r^*(1)$. Every lower degree at one vanishes.

We have kept the integral coefficients odd on the whole interval. The moment targets at one now satisfy the request in §8. The smallness of the adjustment on the scale of the real means will follow from

$$
 \log P_r^*(1)\le \frac{r+1}{1000}\sum_{d=p^i\le P}\frac{\log p}{\phi(d)}<r+1.
\tag{43}
$$

Indeed $\phi(d)\ge d/2$, $\log P<13$ and $\sum_{2\le d\le P}1/d\le\log P$.

## 20. Realization by bounded means

For integer $b\ge0$ use the sign $v_b(x)$ of the second-kind Chebyshev polynomial of degree $b$ at $2x-1$ on $[0,1]$. Choose either sign at zeros. Then

$$
 \int_0^1 x^j v_b(x)\,dx=
 \begin{cases}
 0&0\le j<b,\\
 4^{-b}&j=b .
 \end{cases}
\tag{44}
$$

Indeed set $2x-1=\cos\theta$. The sign becomes the sign of $\sin((b+1)\theta)$. Its odd periodic extension is orthogonal to the sine frequencies one through $b$. These span $\sin\theta$ times polynomials in $\cos\theta$ of degree below $b$. For the last integral the shifted polynomial has leading coefficient $4^b$ and integral in absolute value one, by the sine formula. In particular $v_0=1$.

All vectors on a cycle are extended periodically. To realize the top data at $q$ and $m$ use first the means

$$
 \frac{q}{N} S_j
  + \frac{16m}{N^3}\, Y_m(j)\, v_2(j/N)\, c_j ,
\qquad
 c_j=
 \begin{cases}
  3/5 & j\bmod q<2m,\\
  9/5 & j\bmod q\ge 2m .
 \end{cases}
\tag{45}
$$

Here $S$ denotes the coefficients of (29). By (11), $qD/N<0.6$. By (38),

$$
 \frac{16m}{N^3}\|Y_m\|_\infty
       \le\frac{192mc}{N^3}
       <\frac{192}{81\cdot1.67^3}<0.51 .
$$

Consequently the peak in (45) is at most $\max(0.6+0.51\cdot3/5,0.51\cdot9/5)<0.92$.

To this add the terms

$$
 \frac{d4^b}{N^{b+1}}\,Y_d(j)\,v_b(j/N)
\tag{46}
$$

at each free entry of §§17–18. The combined absolute cost of these terms is less than $0.013$ by (41) and (42). This gives a vector of peak below $0.933$.

## 21. The continuous averages

For $0\le a\le H$ let $L_a$ denote the orthonormal Legendre polynomial on $[0,1]$ with positive leading coefficient. We use its sup norm $\sqrt{2a+1}$ and leading coefficient $\gamma_a=\sqrt{2a+1}\binom{2a}{a}$ [9]. Write the trimmed test functions of §19 in the normalized form

$$
 \zeta^j L_a(j/N).
\tag{47}
$$

Include $\zeta=1$ for ordinary powers through $r$. We aim for equality with $A$ after taking sums against these functions and dividing by $N$. The change of basis is invertible.

First compute each normalized pairing of (45)–(46) with (47) by taking a full-period average for the periodic part, including $\zeta^j$, and independently an integral over $x\in[0,1]$ for the functions of $j/N$. We can do this for the original prime-power list using the lift before the step in §19. Restriction then gives the pairings for the final lift on the trimmed list.

The first term of (45) is purely primitive at $q$ by (29), where only degree zero is tested. For the second term, the average of $c_j$ on each class modulo $m$ is one. Thus at frequencies of order dividing $m$ its periodic vector acts as $Y_m$ with the displayed normalization. The only other possible order is $q$, where the integral of $v_2$ vanishes. The terms in (46) have primitive frequencies only at their own order.

For every free entry the integral (44) annihilates all lower degrees. In degree $b$ it gives a normalized pairing of

$$
 \frac{\gamma_b}{N^{b+1}}\sum_{j<d}Y_d(j)\zeta^j
          =\frac{\gamma_b}{N^{b+1}} A[b;\zeta].
$$

This is exactly the pairing of the lift with (47), since the lower moments vanish. No estimate on the leading coefficient is needed here. Each internal order away from three has target zero as required. At one the model pairings vanish. The only discrepancy there is at degree $r$, bounded by

$$
 \frac{4\sqrt{2r+1}\,4^r r! P_r^*(1)}{N^{r+1}}<1/N .
\tag{48}
$$

Here use (43), $1\le r\le H<2^{28}$ and $M>42407$. This is the reason to trim the list before choosing the last adjustment.

## 22. Exact matching on the grid

We give details with generous numerical bounds. For a periodic factor $h_j$ of period $a$ and magnitude at most one, and a function $f$ of bounded variation on $[0,1]$, the difference between

$$
 N^{-1}\sum_{j<N} h_j f(j/N)
 \quad\text{and}\quad
 \left(a^{-1}\sum_{j<a} h_j\right)\int_0^1 f(x)\,dx
$$

is at most $(a/N)(2\|f\|_\infty+\operatorname{Var} f)$. Use the intervals corresponding to consecutive complete periods and bound the last incomplete one separately.

Every common period needed for one summand and one test, or for two test frequencies, is at most $P^2=2^{36}$. The Legendre sup norms through $H$ are below $2^{15}$. Each total variation is below $2^{45}$ by subdivision into at most $H+1$ intervals of monotonicity. The functions $v_b$ have variation at most $2b$. Products of two test polynomials, or a test polynomial and $v_b$, have twice the sup norm plus total variation below $2^{63}$. These facts give errors below $2^{100}/N$ per pairing, since each summand in (45)–(46) has periodic amplitude below one.

The number of summands is below $2^{19}$. Including (48), the normalized moment errors are all below $2^{121}/N$. Meanwhile the Gram matrix of (47), pairing each function with the conjugate of another under normalized counting, differs entrywise from the identity by less than $2^{100}/N$. Indeed the corresponding period averages vanish at unequal frequencies, and equal frequencies use orthonormality on $[0,1]$. The dimension is at most $H+1+2P^2<2^{38}$, so the inverse has maximum absolute row sum at most two by a geometric series.

To correct the errors add a combination of the conjugated functions, with coefficients given by the inverse acting on the desired changes. The sup cost is at most

$$
 2^{38}\cdot 2^{15}\cdot 2\cdot 2^{121}/N < 0.001 .
$$

Taking real parts preserves every target since the list is closed under conjugation. For odd $r$, average with the negative reversal. This preserves agreement with the final lift by (33) with the lower-degree terms also included, or simply by expanding $(N-1-j)^a$ at each conjugate frequency. Thus the real means agree with $A$ throughout the trimmed list and have magnitude below $0.934<15/16$.

## 23. Attainment and sharp doubling

Lemmas 4 and 5, with (26) and §19 for the trimmed list, now give signs at $N$ of each exact order $1\le r\le H$, with negative reflection for odd $r$. Indeed the real and integral vectors have the required ordinary moments and their difference annihilates the entire close span. Formula (17) follows. This gives attainment at the specified length directly.

For every request in (4), §6 excludes every length below $2N$ except $N$. At even requests §7 rules out (2) there. Concatenation gives the reflected exact solution at $2N$. For odd requests the one at $N$ already has (2). The upper bound from §7 also gives the claimed maximum, completing the proof of Theorem 1.

## 24. The prime 31 and the cost of either reflection

We now return to (5)–(7) and use the notation of §2 throughout the remaining proof. Here $k=k_{31}$ and $H=H_{31}$. A single block of 31 entries will decide each column of (7). Sections 25–29 give the reduction and computation. Sections 30–36 match the required integral and real data. Sections 37–41 recover signs even with prescribed sites. Section 42 counts the profiles at the maximum.

Call $d$ internal if $d\mid B$, and external otherwise. Use this convention even when $n$ has additional divisors.

We use the following bounds.

$$
\begin{gathered}
 3953038.104<\log B<3953038.105,\qquad
 1.34980<B/(qD)<1.34981,\\
 B/m\equiv14\pmod{62},\quad T/2<K<W<T,\\
 3953013<b_q(K)<b_q(W+1)<3953018 .
\end{gathered}
\tag{49}
$$

For internal odd prime powers $d$ other than $g=3953353$, $b_d(K)>3953043$. At $g$ we use

$$
\begin{aligned}
 \log(11B+g)-\tfrac12\log(g-1)&<b_g(K),\\
 \log(23B+g)-\tfrac12\log(g-1)&<b_g(K+6m).
\end{aligned}
\tag{50}
$$

Every external prime $p$ satisfies $b_p(W+1)<3953000$, with $3952959$ in place of $3953000$ except for $p_*=3953393$. Also

$$
 4p_*^{1+\lceil W/(p_*-1)\rceil}<10^{-6} B .
\tag{51}
$$

For an external nonprime power of an odd prime other than 31,

$$
 b_d(W+1)<3946000.
\tag{52}
$$

Here and later the exact comparisons are reproducible in **parameters.py**. We specify a way to check them. For the internal bounds use the largest eligible base at each exponent in (5), using 3953317 before $g$. For external primes the first two are $3953393,3953437$. For (52) use the smallest excluded base other than 31 at exponents two through twelve, with base three from twelve on. This works since $(\log p)/(p^{i-1}(p-1))$ decreases with real $p\ge3$ at fixed $i$, and with $i$ at fixed $p$.

For $1\le y\le2$ and $z=(y-1)/(y+1)$, a lower bound for $\log y$ is $2\sum_{j=0}^{15}z^{2j+1}/(2j+1)$. Add $2z^{33}/(33(1-z^2))$ for an upper bound by the geometric series. Use powers of two to reduce arguments to this range. Sieve through 3953500 and multiply the odd primes in increasing order for each of the eleven cutoffs in (5), beginning with $T$. To bound $B$, keep lower and upper integers with a common power of two as multiplier. Whenever the upper integer exceeds 152 bits, shift both by 24 bits, rounding outward and increasing the exponent accordingly. The last two integers, with multiplier $2^{5702880}$, are

$$
\begin{gathered}
 494101926189089721693406427186447636906353500,\\
 494101926189089721693406427186447661266799750 .
\end{gathered}
$$

These suffice for (49)–(51), including the digit count in §1. Keep the product modulo $2q$ separately. For (50) use $\log(jB+g)<\log B+\log j+10^{-6}$.

## 25. Divisibility of candidate lengths

For any solution of (1) at a request in (6), §3 gives $T\mid n$ since $r+1>2^{39}$. If an internal odd prime power $d$ fails to divide $n$, the geometric mean at the primitive roots is at least $\exp b_d(r)$.

For $n\le23B$ this forces every internal odd $d$ except possibly $g$ to divide $n$, since $\log n<3953043$. At $g$, let $S_i$ be the sums of signs by classes modulo $g$. Parseval gives

$$
 \sum_{\zeta^g=1}|F(\zeta)|^2=g\sum_{i<g} S_i^2\le(n+g)^2 .
$$

Thus the geometric mean at primitive roots is at most $(n+g)/\sqrt{g-1}$. By (50), $g$ divides $n$ through $11B$ for every row and through $23B$ for $s\ge7$. This proves the claimed compulsory lengths.

## 26. Valuations at powers of 31

Take a word at $n=hB$, $1\le h\le23$, and order at least $r$ in (6). For $1\le i<4$ write $d=31^i$, $t=q/d$. We have

$$
 \Phi_d^{t-1}\mid F .
\tag{53}
$$

Otherwise let the actual multiplicity be $v<t-1$. At a primitive root of order $d$ the Taylor coefficient of degree $v$ is nonzero and divisible by $(1-\zeta)^r$. Its conjugates have magnitude at most $\binom n{v+1}\le n^{t-1}$. But

$$
 (t-1)\log n<t\cdot3953013<b_d(K),
$$

since $t\le29791$ and $29791\cdot30<3953013$. This contradicts the norm bound.

Let $S_j$ now denote the class sums modulo $q$ and $S(X)=\sum_{j<q} S_jX^j$. The zero moments in (1) and (53) imply $S=0$ at every $m$th root. At a primitive $q$th root $\zeta$, by (8) we need

$$
\begin{aligned}
 \nu_q(S(\zeta))&\ge r+\sum_{i=1}^{3}(q/31^i-1)\phi(31^i)\\
 &= r+3\phi(q)-(m-1)\\
 &=m[(u+3)30+s]+\rho .
\end{aligned}
\tag{54}
$$

## 27. The integral block test

For $0\le j<m$ write $S_{j+mi}=W_{j,i}$, $0\le i<31$, with polynomial $W_j$. At each $j$ the sum of its entries is zero by vanishing at all $m$th roots. Put $\omega=\zeta^m$. For a vector $Z$ of length 31 use

$$
 c_b(Z)=\sum_{i<31}\binom ib Z_i\pmod{31}.
$$

**Lemma 6.** Given the zero sums on these blocks, (54) is equivalent to the following conditions.

$$
\begin{gathered}
 W_j=D Z_j,\qquad Z_j\in\mathbb Z^{31},\qquad c_b(Z_j)=0\quad(0\le b<s),\\
 y_j=c_s(Z_j),\qquad
 \sum_{j<m}\binom jb y_j=0\pmod{31}\quad(0\le b<\rho).
\end{gathered}
\tag{55}
$$

**Proof.** Write $w_0=(u+3)30+s$. Expand

$$
 S(\zeta)=\sum_{b<m}(\zeta-1)^b\sum_{j<m}\binom jb W_j(\omega).
$$

The valuation at $q$ of an element of $\mathbb Z[\omega]$ is $m$ times its valuation at 31, by (8) and the maps reducing the roots to one. Finite summand valuations are therefore distinct modulo $m$. The smallest must give the valuation of the sum whenever it is nonzero. Thus all inner sums need valuation at least $w_0$ at 31, and the first $\rho$ need at least $w_0+1$.

The first conditions mean $\nu_{31}(W_j(\omega))\ge w_0$ for every $j$ by triangular inversion. In particular $W_j(\omega)$ is divisible by $D(\omega-1)$. Lift the quotient to an integer polynomial. After multiplying back and reducing modulo $X^{31}-1$ the result agrees with $W_j$ at $\omega$ and at one, hence agrees throughout. This gives coefficientwise divisibility by $D$. Expand $Z_j$ in powers of $X-1$ at one. Its constant term is zero. Any term of positive degree with coefficient divisible by 31 has valuation at least 31. As $s\le30$, the valuation test after removing $D$ is exactly the vanishing of the first $s$ residues. The residue of $W_j(\omega)$ after dividing by $(\omega-1)^{w_0}$ is $c_s(Z_j)$ times a fixed nonzero scalar. The extra conditions are precisely the second line of (55). This proves both directions.

**Parities, size and reflection.** Since $m\mid n$, the required parities of $Z_{j,i}$ are those of the class sizes at $i$ on $n/m$ consecutive sites modulo 31. They are the same in every block. Write $\alpha=B/(qD)$. For $1\le h\le23$ the size constraint is

$$
 |Z_{j,i}|\le C_h=\lfloor h\alpha\rfloor .
\tag{56}
$$

Indeed the class sizes are the two integers adjacent to $h\alpha D$, and (49) gives the same floor for $h\alpha$ with distance more than $1/D$ from either endpoint. At reflection sign $\sigma$ one needs

$$
 Z_{m-1-j,\,n/m-1-i}=\sigma Z_{j,i},
\tag{57}
$$

with second indices reduced modulo 31. In particular the middle block is fixed up to that sign.

Conversely for the arithmetic constraints it suffices to find one block $Z$ satisfying the sum, parity, size and first line of (55), also with the stated symmetry on the block when required. Repeating it gives (57) in that case, and the second line of (55) follows from $\sum_{j<m}\binom jb=\binom m{b+1}$, divisible by 31 for $0\le b<\rho\le m-1$. We will prove that every profile satisfying all these constraints is realized. This includes profiles with different blocks.

## 28. Checking the 31 entries

Reduce $n/m$ modulo 62 to $R=14h\bmod 62$ by (49), and set $w=\min(R,62-R)$. When $R<31$ the first $w$ entries have odd size and the others have even size. When $R>31$ the last $w$ have odd size. Rotate in the latter case to place the odd ones first. In these coordinates the partner of $i$ is $w-1-i$ modulo 31. Rotation preserves the moment conditions by the binomial theorem and leaves $c_s$ unchanged when the earlier moments vanish. Indeed the factorials through $s$ are invertible in the field.

For $1\le h\le22$, $C_h<31$. The three entries in (7) are the largest values of $s\le30$ for which one block passes in the corresponding convention, with zero used if the set is empty. Smaller positive $s$ then work. The calculation in **blocks31.py** is included as part of the proof. We give details of the verification so that its exhaustiveness can be checked without trusting a search procedure.

Let $x_i=2i-w+1$ in the field of 31 elements. A block passes the vanishing conditions $c_b=0$ for $b<s$ precisely when its entries are the values modulo 31 of a polynomial in $x_i$ of degree at most $30-s$. To see this, every such polynomial works since every monomial of degree at most 29 sums to zero over the field. This follows by scaling the variable, with the constant case immediate. The $s$ linear conditions are independent by the triangular binomial matrix on the first $s$ columns. The proposed subspace has dimension $31-s$ by uniqueness of interpolation.

Reflection takes $x$ to $-x$. Hence in the positive case one can use only a polynomial in $x_i^2$ of degree at most $\lfloor(30-s)/2\rfloor$. In the negative case use $x_i$ times a polynomial in $x_i^2$ of degree at most $\lfloor(29-s)/2\rfloor$, taking the zero space for a negative degree. Here uniqueness gives the required parity of the polynomial. Use one position per pair in these cases. Also use the fixed position for positive reflection. For negative reflection set that position to zero. It has even size since $w$ is even and the index is $(w-1+31)/2$.

Assign each used position its list of integers in $[-C_h,C_h]$ of the specified parity. The entries have distinct residues in each list, since a difference would have to be a multiple of 62. Take as many initial positions as the dimension, preferring shorter lists and then smaller indices. The values there determine the others on the used slots by interpolation. Divide out and restore the $x_i$ factor when present. For each remaining slot the resulting value is a linear form over the field in the initial entries. Require it to be in the allowed residue list, recover the integers, restore any paired positions and check the integer sum. Every reconstructed block is also checked directly against the original equations.

For clarity, with initial tuple $(a,b)$ split into two parts, let $l_j(a)+t_j(b)$ be the predicted residue at a remaining slot with allowed set $V_j$. Precompute, for every residue $v$, the set of all indices of $b$ with $v+t_j(b)\in V_j$. For each $a$ intersect these sets over all $j$ at $v=l_j(a)$. This gives exactly the passing tuples before the integer sum test. The program stores each set as bits of an integer. It visits all $a$ and uses the full Cartesian product for $b$. When there are no prediction rows, the whole product is passed to the integer sum test. Stopping at a witness is used only for positive tests. To check a maximum one needs success there and failure one higher, omitting the latter test at 30. A positive test in either reflection supplies unrestricted success. An unrestricted failure gives both reflected failures.

At $h=3$ we obtain exactly four solutions at $s=14$. They are the following row, its reflection, and their negatives.

$$
\begin{gathered}
 (1,-1,-3,-3,1,-1,-3,3,1,3,3,1,3,1,3,-3,\\
 \qquad 1,-3,1,-3,-2,-2,2,0,0,2,-4,0,2,-2,2).
\end{gathered}
\tag{58}
$$

The displayed row and its reflection have $c_{14}=2$, and their negatives have $c_{14}=-2$. In particular no block works for $s=15$ here. The four form a single orbit of size four, so none has either reflection sign.

For $h\ge23$, $31/(h\alpha)<0.9986$. In the rotated coordinates choose values $31-w$ on the first $w$ sites and $-w$ elsewhere for positive reflection. They are constant modulo 31 and sum to zero. For negative reflection put $31$ and $-31$ on each of the odd pairs and zero elsewhere. These choices satisfy the binomial conditions through every required degree. They include the zero block if $w=0$. Repeating them supplies the required arithmetic data at all these lengths.

## 29. The realization statement

Here is the sufficiency assertion that finishes the table. Use any $h\ge1$, $n=hB$ and request (6). Take any blocks satisfying (55), the parities and zero sums as above. Through $h=23$ use (56). Above that take blocks bounded by 31. In the reflected version impose (57) with $\sigma=(-1)^r$.

**Theorem 7.** Every such profile is the vector of class sums modulo $q$ for some word of length $n$ and exact order $r$, with the stated symmetry when required. Any signs can be specified in advance on a set of at most $2^{-300}n$ positions, consistently with the symmetry in that case.

We first deduce the conclusions assuming Theorem 7. For either order convention the appropriate block is necessary at $h\le22$ by §§26–27, and sufficient by repetition and Theorem 7. At $h\ge23$ use the explicit blocks above. If one accepts order at least $r$ and either reflection, use the larger of $A,P$. In fact if the chosen sign is opposite to $(-1)^r$ and $\rho<m-1$, request exact order $r+1$ in the same row. If $\rho=m-1$ then $r$ has parity $s$. A block with the opposite symmetry and $c_b=0$ below $s$ also has $c_s=0$ since reversing the positions multiplies $c_s$ by $(-1)^s$. Use row $s+1$ when $s<30$. For $s=30$ the positive sign suffices whenever either works in this last case by (7).

The small rows $s\le6$ find the first success even for either specified sign by $h=3$. The rest do so by $h=23$. Thus §25 gives global minimality. At $s=14$ there is no block at $h=1,2$ and no reflected block at $h=3$. At $h=4$ both block tests pass. The last order in this row is $H$ and the next row fails at $h=3$. This proves Theorems 2 and 3 subject to the realization.

By (49), (56) and the finite floors of $h\alpha$ we have

$$
 q\|S\|_\infty/n\le0.9986 .
\tag{59}
$$

Here and below $\|S\|_\infty$ means the largest absolute class sum. Also $h\le2$ implies $s\le6$ by the arithmetic test, so in particular $r\le H$ in that case.

## 30. A list of linear tests

Use $M=\log n$, $U=2^{25}$ and the raw moments of §3. We take the following list, using all primitive roots of each stated order.

* At one take degrees zero through $r$.
* For $d=31^i$, $1\le i\le4$, take degrees below $t=q/d$.
* At every power $d=p^i\le U$ of a prime $p\ne31$, take degrees below $M_d=\lceil 2^{24}/\phi(d)\rceil$ if internal, and just degree zero if external.

The tests include every frequency on the $q$-cycle in degree zero. Thus agreement implies agreement of all class sums there. Our first objective is an integral $A$ of grade $n-1$, meaning a vector with $n$ coefficient slots. It should have all coefficients odd, have exactly the desired order, have class sums $S$ and permit bounded real coefficients matching all its tests. In the reflected case impose the same reflection on both vectors.

Recall from §3 that $Y_d(A,b)$ denotes the primitive projection. It vanishes on evaluation at nonprimitive roots. Its peak is at most twice the largest absolute power-basis coordinate.

## 31. The odd lift

Let $\mathcal I$ and $\mathcal E$ consist of the internal and external orders in the last item of §30. Define

$$
\begin{aligned}
 P_0&=(X-1)^r\prod_{d\in\mathcal I}\Phi_d^{M_d}
                      \prod_{i=1}^{3}\Phi_{31^i}^{q/31^i-1},\\
 P_1&=\prod_{d\in\mathcal I}\Phi_d^{M_d}
      \prod_{d\in\mathcal E}\Phi_d
      \prod_{i=1}^{4}\Phi_{31^i}^{q/31^i}.
\end{aligned}
\tag{60}
$$

The second product polynomial omits the order one. Each prime power contributes at most $2U$ to the degree. Hence the degrees of $(X-1)^r P_1$ and $P_0$ are below $W+1+2U^2$, which even after adding $U$ is below $2^{52}$. All low-degree adjustments made below fit in the given grade.

Modulo two $P_0$ divides $U_n$. At each odd order in $P_0$, the multiplicity in $U_n$ is at least $T$, by Frobenius and separability. At powers of two $\Phi_d$ reduces to $(X-1)^{\phi(d)}$ and $M_d\phi(d)=2^{24}$. Thus the total charge at one is $r+25\cdot2^{24}<T$. Lift the quotient to the polynomial $V$ with binary coefficients. It is reciprocal in grade $a=n-1-\deg P_0$, since the quotient is reciprocal in that grade modulo two. Then $P_0V$ has all coefficients odd and the reflection sign $(-1)^r$.

At a primitive $q$th root $\zeta$, (8) makes $P_0(\zeta)$ an associate of $1-\zeta$ raised to the exponent on the right of (54). By (55) the ratio $S(\zeta)/P_0(\zeta)$ is integral in $\mathbb Z[\zeta]$. Also $P_0$ is invertible modulo $(2,\Phi_q)$ by the odd orders in its factorization and separability. Since the cycle has the prescribed parities, $S$ and $U_n$ agree modulo $(2,\Phi_q)$. Hence

$$
 Z=(S/P_0-V)/2\pmod{\Phi_q}
$$

is integral. In the unrestricted case choose a representative $Z_0$ of degree below $\phi(q)$.

In the reflected case $Z$ is reciprocal in grade $a$ in this quotient, using inverses of $X$ and (57). Divide it by $1+X$, a unit since $\Phi_q(-1)=1$. Lift the result in degree below $\phi(q)$ and add its reciprocal in grade $a$. The resulting $Z_0$ represents $Z$ since $1/(1+X)+1/(1+X^{-1})=1$. Now put

$$
 A=P_0(V+2Z_0).
$$

It agrees with $S$ at all primitive $q$th roots. At all other $q$th roots both vanish, by (60), $r>0$ and the zero block sums. Thus $A$ has exactly the required class sums. We have initially imposed the vanishing at every internal order away from 31, and the vanishing below the highest degree at each lower power of 31 in §30.

## 32. Rounding independent entries

Away from one and $q$ there is one free entry at each of the following orders. Take $b=t-1$ at $d=31^i$ with $1\le i\le3$, and $b=0$ at $d\in\mathcal E$. To change that entry alone while preserving the moments below $r$ at one, use

$$
 2RG,\qquad R=(X-1)^r P_1/\Phi_d,\qquad \deg G<\phi(d)
\tag{61}
$$

with $G$ integral. Also add the mate $\sigma X^{n-1}(2RG)(1/X)$ in the reflected case. The indicated divisibilities persist under reversal. Since the lower moments at $d$ vanish, the mate acts on degree $b$ at $\xi$ by

$$
 z'=\sigma(-1)^b\xi^{n-1}\overline z .
\tag{62}
$$

It acts on the projections by a signed permutation.

The moment at primitive $\xi$ from (61) can vary over exactly the ideal

$$
 2b!(\xi\Phi'_d(\xi))^b (R/\Phi_d^b)(\xi)\mathbb Z[\xi].
$$

Indeed $(X\,d/dX)^b$ gives the raw moment and the lower derivatives vanish at this root. By (8), after removing $2b!$ the remaining generator is an associate of a power of $1-\xi$. Write $v$ for its valuation divided by $\phi(d)$. Thus the possible changes contain independent multiples of $2b!p^{\lceil v\rceil}$ in the power basis for $d=p^i$.

Round the changes toward the negatives of the current coordinates. In the reflected case round toward minus half the current coordinates before taking the mate, since (62) fixes the current projection. Using the projection bound from §3 and at most another two for the mate gives final projections $Y_d=Y_d(A,b)$ satisfying

$$
 \|Y_d\|_\infty\le 4b!p^{\lceil v\rceil}.
\tag{63}
$$

The different adjustments preserve each other and the $q$-cycle.

## 33. Costs at the lower powers of 31

For $d=31^i$ with $i=1,2,3$ and $t=q/d$, (8) gives

$$
\begin{aligned}
 v &= r/\phi(d)+(i-1)t+\sum_{j=i+1}^4 31^{4-j}
                           +(t-1)(i-1/30)\\
   &= r/\phi(d)+(i-1)t+i(t-1).
\end{aligned}
\tag{64}
$$

Each smaller power contributes $t$, and the larger ones cancel the derivative denominator. We claim in all three cases

$$
 \frac{d4^{t-1}}{n^t}\|Y_d\|_\infty<10^{-8}.
\tag{65}
$$

Use $n>c\cdot31^{u+7}$. For $h\le2$ take $c=1$ and $r\le H$. For $h\ge3$ take $c=4$ and $r\le W$. The bounds for $\lceil v\rceil-t(u+7)$ in order of increasing $i$ are

$$
\begin{array}{c|rrr}
 c&1\text{st power}&2\text{nd power}&3\text{rd power}\\ \hline
 1&-162858&-3333&-48\\
 4&-146970&-2820&-31
\end{array}
$$

In each case multiply 31 to the tabulated power by $4d4^{t-1}(t-1)!/c^t$. The six rational comparisons, included in the parameter check, prove (65) by (63).

## 34. Exterior costs and the exact moment

For an external prime $p$ we have $v=r/(p-1)$ since $p^2>U$. By (51) the cost $d\|Y_d\|_\infty/n$ at $p_*$ is below $10^{-6}$. The sum of the remaining prime costs is at most

$$
 4U^3\exp(3952959-M)<10^{-10},
$$

using §24 and one factor $p$ for rounding the exponent.

For an external nonprime power $d=p^i$ in $\mathcal E$ we have $\phi(d)/\log p>260000$ by (52). No power of two in our list is external. Each smaller power contributes to $v$ at most $(2^{24}+\phi(p^j))/\phi(d)$ for $1\le j<i$, including any external predecessors. Larger powers cost one each. By (8), including the rounding, this gives

$$
 \lceil v\rceil\log p\le3946000+
   25\cdot 2^{24}/260000+27\log U <3949000 .
$$

Indeed the lower totients sum to less than $\phi(d)$ and there are at most 25 exponents in all. This group costs less than $4U^2\exp(3949000-M)<10^{-10}$. Together with (65) we obtain

$$
 \sum_d \frac{d4^b}{n^{b+1}}\|Y_d\|_\infty<0.000002
\tag{66}
$$

over all entries of §32.

Finally add a multiple of $2(X-1)^rP_1$, with the mate if required. The step in the $r$th ordinary moment is $2r!P_1(1)$ without reflection and $4r!P_1(1)$ with reflection, since $\sigma=(-1)^r$. Choose a nonzero value of magnitude at most $4r!P_1(1)$. All other tests remain unchanged. We have

$$
 \log P_1(1)\le 2\cdot2^{24}(\log U)^2+U\log U<K
\tag{67}
$$

by $\phi(d)\ge d/2$, $\sum_{2\le d\le U}1/d\le\log U$ and the caps in §30, including $t\phi(d)=q-m$ at powers of 31.

## 35. Means on the grid

We next find real coefficients with precisely the listed tests of $A$ and prescribed signs on the selected sites. This will give a phase condition for rounding all sites at once.

For $b\ge0$ use the sign $v_b(x)$ of the second-kind Chebyshev polynomial of degree $b$ at $2x-1$ on $[0,1]$, with either sign at a zero. We have

$$
 \int_0^1 x^a v_b(x)\,dx=
 \begin{cases}
 0&0\le a<b,\\
 4^{-b}&a=b .
 \end{cases}
\tag{68}
$$

Under $2x-1=\cos\theta$ this is the sign of $\sin((b+1)\theta)$. Its odd periodic extension is orthogonal to the sine frequencies one through $b$. These span $\sin\theta$ times the polynomials of degree below $b$ in $\cos\theta$. For the last integral the shifted polynomial has leading coefficient $4^b$ and integral in absolute value one, by the sine formula.

Read each cyclic vector periodically. Start with

$$
 w_j^0=\frac qn S_j+\sum_d \frac{d4^b}{n^{b+1}}Y_d(j)v_b(j/n),
\tag{69}
$$

using the entries of (66). Then $|w_j^0|<0.998602$ by (59) and (66).

For each degree $a$ in §30 take the orthonormal Legendre polynomial $L_a$ on $[0,1]$ with positive leading coefficient. Its sup norm is $\sqrt{2a+1}$ and leading coefficient $\gamma_a=\sqrt{2a+1}\binom{2a}a$ [9]. Write the test functions as

$$
 \psi(j)=\xi^j L_a(j/n).
\tag{70}
$$

We seek agreement after summing against each test and dividing by $n$. The change of basis is invertible. There are fewer than $2^{52}$ tests by §31.

First compute each normalized pairing of (69) with (70) as a full-period average for the periodic part including $\xi^j$, multiplied by a separate integral in $x$ for the functions of $j/n$. The first term acts only at primitive order $q$, since the block sums vanish. There it gives $A[0;\xi]/n$ as required. Each remaining term acts only at its own primitive order. The integral (68) annihilates the lower degrees and the pairing at the top degree $b$ gives

$$
 \frac{\gamma_b}{n^{b+1}}\sum_{j<d} Y_d(j)\xi^j
        =\frac{\gamma_b}{n^{b+1}} A[b;\xi].
$$

This is the normalized pairing for $A$, since lower moments vanish. No estimate on this leading coefficient is needed. The internal orders away from 31 have zero target. At one the only discrepancy is at the top degree $r$. Its magnitude is at most

$$
 \frac{4\sqrt{2r+1}\,4^r r! P_1(1)}{n^{r+1}}<1/n
$$

by (67), $r<2^{40}$ and $M>3953038$.

## 36. Simultaneous correction with prescribed sites

If a periodic factor $h_j$ has period $e$ and magnitude at most one, and $f$ has bounded variation on $[0,1]$, the difference between

$$
 \frac1n\sum_{j<n} h_j f(j/n)\qquad\text{and}\qquad
 \left(\frac1e\sum_{j<e} h_j\right)\int_0^1 f(x)\,dx
$$

is at most $(e/n)(2\|f\|_\infty+\operatorname{Var} f)$. Use the intervals corresponding to consecutive complete periods and bound the last incomplete one separately.

Every common period for one term and test, or for two tests, is at most $U^2=2^{50}$. The Legendre sup norms through $W$ are below $2^{21}$, and total variations below $2^{63}$ by subdivision into intervals of monotonicity. The functions $v_b$ have variation at most $2b$. Thus the products of two test polynomials, or a test polynomial and $v_b$, have twice the sup norm plus total variation below $2^{87}$. Each periodic amplitude in (69) is below one. This gives errors below $2^{138}/n$ per pairing. There are fewer than $2^{26}$ summands, so the normalized moment errors are all below $2^{165}/n$.

The Gram matrix, pairing each test with each conjugated test under normalized counting, differs entrywise from the identity by less than $2^{138}/n$. Indeed the corresponding period averages vanish at unequal frequencies, and equal frequencies use orthonormality on $[0,1]$.

Write $E$ for the prescribed sites, closed under reversal with the prescribed sign in the reflected problem. Then $|E|\le2^{-299}n$. Set $w_j^0$ on $E$ to the prescribed signs. Remove those sites from the Gram matrix sum, still dividing by $n$. Each entry changes by at most $2^{-299}2^{42}$, and the total errors in the moment targets are now below

$$
 2^{165}/n+2^{-299}2^{22}<2^{-276}.
$$

The new Gram matrix has inverse of maximum absolute row sum at most two by a geometric series. On the remaining sites add a linear combination of the conjugate tests with coefficients given by the inverse acting on the desired changes. The cost in sup norm is below

$$
 2^{52}\cdot2^{21}\cdot2\cdot2^{-276}<10^{-6}.
$$

Taking real parts preserves every target since the list is closed under conjugation. Where required, average the result with its signed reversal. Agreement with $A$ is preserved since the tests include lower degrees at each conjugate frequency and we can expand $(n-1-j)^a$. The assigned sites stay unchanged. Denote the resulting vector by $w$. We have

$$
 |w_j|\le0.999\quad (j\notin E),\qquad
 \sum_{j<n}(w_j-A_j)\psi(j)=0\quad\text{for every test}.
\tag{71}
$$

## 37. Character orthogonality

Use integer columns

$$
 v_j=\left((j^b)_{0\le b\le r},\quad
            (1_{j\equiv t\bmod q})_{0\le t<q}\right).
$$

Without reflection use independent sites $I=[0,n)$ and columns $v'_j=v_j$. With reflection use $I=[0,n/2)$ and columns $v'_j=v_j+\sigma v_{n-1-j}$. Intervals of sites are understood to contain only integers. Extend the column formula to all sites.

On $I$ choose independent bits with probabilities $p_j=(1+w_j)/2$, including the forced bits. Target the column sum of the integers $x_j=(1+A_j)/2$. The target equals the mean by (71), because the tests include all ordinary moments through $r$ and all $q$-cycle frequencies. Put

$$
 Q=n^{W+3},\quad d_0=r+1+q,\quad C=1+d_0\log_2 Q<2^{82}M .
$$

Each coordinate has total absolute weight at most $n^{r+1}<Q$. Congruence to the target therefore implies equality since both values are in the range from minimum to maximum. Passing from bits to signs and reflecting if required then gives (1), the nonzero moment at $r$, the assigned signs and the desired profile.

For each $\lambda\in(\mathbb Z/Q)^{d_0}$ write $a_j$ for the representative in $[-1/2,1/2)$ of $\langle\lambda,v'_j\rangle/Q$. Put

$$
 V=\sum_{j\in I}p_j(1-p_j)a_j^2 .
$$

Call the parameter close if $V\le C$. By finite character orthogonality the probability of equality is the average, over all parameters, of

$$
 \exp\left(-2\pi\mathrm i\sum_{j\in I} x_j a_j\right)
 \prod_{j\in I}(1-p_j+p_j\exp(2\pi\mathrm i a_j)).
\tag{72}
$$

The modulus is at most $\exp(-8V)$ by squaring the individual factors and using $|\sin(\pi a_j)|\ge2|a_j|$. The nonclose terms together have modulus below $1/2$ before averaging.

We prove below that every close representative lies in the span of (70) and

$$
 \|a\|_\infty^2\le 2^{363}M/n<\exp(-3952000).
\tag{73}
$$

These assertions suffice. In fact (71) then gives $\sum_{j\in I}(p_j-x_j)a_j=0$. In the reflected case the two half sums over the full grid agree, since $a_{n-1-j}=\sigma a_j$ in the absence of ties. Thus the product in (72) can be centered at its mean. For one centered bit with parameter $p$ and argument $z=2\pi a_j$, the real part of its characteristic function is at least $1-z^2/2>1/2$. Its imaginary part has absolute value at most $|z|^3p(1-p)/6$, by subtraction of the linear term. Hence the total argument in absolute value is at most

$$
 100\,\|a\|_\infty V
 \le100\,(2^{363} M/n)^{1/2}2^{82}M<1
$$

using $M\ge3953038$ and monotonicity in that range. Every close term has positive real part, and the zero parameter gives one. This proves positive probability.

## 38. Dispersion despite fixed signs

Write $a_j=B_0(j)+c_j+g_j$ on the grid, with $B_0$ an ordinary polynomial of degree at most $r$, $c_j$ periodic modulo $q$ and $g_j$ integral. This follows directly from the columns. For a close parameter we have

$$
 \sum_{j\notin E} a_j^2\le 8200 C<2^{96}M ,
$$

since $p_j(1-p_j)>1/4100$ off the assigned set. Even at ties the squares agree under reflection.

Put $L=2^{88}$. There is a nonzero polynomial $C_0$ of degree at most $L$ with coefficients $0,\pm1$ and both ends units divisible by $(X-1)^{W+1}$ and $X^q-1$. Indeed form the lists of ordinary moment sums through $W$, together with the counts in all classes modulo $q$, over subsets of $0,\ldots,L$. The base-two log of the number of possible lists is at most

$$
 1+89(W+1)(W+2)/2+89q<L .
$$

Use the bound $1+(L+1)L^b$ per ordinary degree. Subtract colliding subsets and remove initial zeros.

Let $S_0$ be the forward shift. Every stencil $C_0(S_0^b)$ with nonzero integral stride annihilates both $B_0$ and $c$. Hence it takes integral values on $a$ wherever it fits. At any site choose the longer direction and all strides in it of magnitudes through $\lfloor(n-1)/(2L)\rfloor$. The distance to the nearest integer at the first site is at most the sum of absolute values over the other sites of each stencil. On squaring use Cauchy's inequality with at most $L$ terms. Any other site occurs at most $L$ times as the stride varies. Writing $Z=\|a\|_\infty$, we obtain

$$
 Z^2\le\frac{4L^3}{n}\sum_{j<n}a_j^2
       \le\frac{4L^3}{n}(2^{96}M+2^{-299}nZ^2).
$$

The last coefficient of $Z^2$ is below $1/2$. Absorbing this term gives (73), since $8L^3 2^{96}=2^{363}$ and $M\exp(-M)$ decreases on the range considered. In particular every fitting stencil vanishes, as $(L+1)Z<1$.

## 39. An integral recurrence and its leading coefficients

Extend $a$ and $g$ to all integers by $C_0(S_0)$, preserving the relation with $B_0,c$ and integrality of $g$. For $1\le b\le L+1$ the sequence $C_0(S_0^b)g$ satisfies the recurrence and vanishes on at least $L$ consecutive sites, so vanishes identically. Every common root of the polynomials $C_0(X^b)$ is nonzero and repeats a power among its first $L+1$ powers. Its order is at most $L$. Taking a polynomial greatest common divisor gives

$$
 g_j=\sum_{d\le L}\ \sum_{\xi\ \mathrm{primitive\ of\ order}\ d}
              \xi^j P_\xi(j).
\tag{74}
$$

Indeed at each root the degrees below its multiplicity give solutions of the recurrence. These solutions are independent, by applying the other root factors in the shift and then differences. Their number equals the degree, so they span. Solving on consecutive sites shows the coefficients lie in a cyclotomic field. By uniqueness, conjugate roots have conjugate polynomials. In particular each polynomial has coefficients in $\mathbb Q(\xi)$ by the automorphisms fixing $\xi$.

Let $\mu_d$ be the degree at order $d$ plus one, or zero when absent. Raise it at one to at least $r+1$, and at every nontrivial divisor of $q$ to at least one. All $\mu_d\le L$. An order is present when $\mu_d>0$. We except $d=1$ when $\mu_1=r+1$, and nontrivial divisors of $q$ when $\mu_d=1$. At every other present order put $b=\mu_d-1$. The top coefficient is unchanged in the expansion for $a$.

For such an order let $\beta_\xi$ be $b!$ times this leading coefficient. First we bound it at every conjugate by

$$
 |\beta_\xi|\le \exp(-1976000)(6\max(1,b)/n)^b .
\tag{75}
$$

In the representative sequence average the shifts indexed by $0\le j<de$ with weights $\xi^{-j}/(de)$, for each $1\le e\le L$, repeating each average $L$ times. At any other frequency of order $e$ this reduces degree until the term disappears since the relative phase sums to zero over those shifts. At $\xi$ it preserves the leading coefficient. These operations lose at most $L^4<n/4$ sites and cannot increase the maximum modulus. Demodulate by $\xi^{-j}$. For $b>0$ take the $b$th difference at stride $\lfloor n/(2b)\rfloor\ge n/(3b)$. This gives (75), with the constant case immediate.

Conversely, from $\prod_e\Phi_e^{\mu_e}$ with $\Phi_1=X-1$ delete one linear factor $X-\xi$. Apply the resulting polynomial in $S_0$ to $g$ at zero. The result is a nonzero algebraic integer equal to

$$
 \xi^b\beta_\xi\,\Phi'_d(\xi)^{\mu_d}
                \prod_{e\ne d}\Phi_e(\xi)^{\mu_e}.
\tag{76}
$$

Only the highest term at the selected frequency survives. The derivative divides $d\xi^{d-1}$ in the algebraic integers. The absolute norm of $\Phi_e(\xi)$ equals one unless $e/d$ or $d/e$ is a positive integral power of a prime $p$. In that case the norm is $p^{\phi(\min(d,e))}$ by [8], including evaluation at one.

## 40. Removing mixed orders

Set $v_d=\phi(d)\mu_d$. Give the neighbors $e$ just described weights $w_{de}=\log p$ for smaller ones, and $\phi(d)\log p/\phi(e)$ for larger ones. The total weight is at most $5\log L<310$. Smaller neighbors cost at most $\log d$. For the others sum $2\log p/p^j$ through $p^j\le L$ and use $\lfloor L/p^j\rfloor\ge L/(2p^j)$ in the expansion of $\log(L!)$.

By (75) and the norm of (76), at a present nonexceptional order

$$
 1976000+b(M-\log(6\max(1,b)))-\mu_d\log d
       \le\frac{\sum_{e\sim d} w_{de}v_e}{\phi(d)} .
\tag{77}
$$

Here the relation in the sum indicates neighbors. Since $\log(6L)<63$ and $\log L<61$, we have

$$
 1970000 v_d\le(1970000+3952000 b)\phi(d)
              \le\sum_{e\sim d}w_{de}v_e .
\tag{78}
$$

The maximum of $v_d$ must therefore be at an exceptional order. Since $q<K$, it is at one and $\mu_1=r+1$. Separating its contribution and taking a maximum over $d>1$ gives

$$
 \max_{d>1}v_d\le \max\left(q,\frac{62(W+1)}{1970000-310}\right)
                 <33000000 .
$$

Call an order mixed if it has at least two distinct prime divisors. Such an order has no neighbor one. Thus $v_d<5200$ there by (78). With at least three prime divisors every neighbor is mixed, giving $v_d<1$, hence absence.

At a prime power we have so far

$$
 v_{p^i}\le\frac{(W+1)\log p+310\cdot33000000}{1970000}.
\tag{79}
$$

This holds also at the exceptional divisors of $q$, directly with $p=31$. For $d=p^i l^j$ with distinct primes $p,l$ and positive exponents, the only possible prime-power neighbors are $p^i,l^j$. By (79) their combined contribution after division by $\phi(d)$ is below

$$
 \frac{2(W+1)\cdot0.7\cdot0.55+310\cdot33000000\cdot0.9}{1970000}
 <410000 .
$$

Indeed $\log p/(p-1)$ decreases and the maximum of $(\log p+\log l)/((p-1)(l-1))$ occurs at two and three by the same monotonicity. The other neighbors together contribute at most $310\cdot5200/2$. This contradicts (78) for a present order and eliminates all mixed orders.

## 41. Bounding the surviving orders

At powers of each $p$ take a maximum over that prime. By (78)

$$
 v_{p^i}\le 530000\log p ,
\tag{80}
$$

since $W+1<530000(1970000-310)$ and $q<530000\log31$. Hence a present $d=p^i$ satisfies $d/2\le530000\log d$, giving $d\le U$ by monotonicity in this range. Also $530000\log U<2^{24}$, so (80) suffices for the internal caps away from 31. At $d\in\mathcal E$ the right side of (77) is at most

$$
 \frac{(W+1+310\cdot530000)\log p}{\phi(d)}
      \le1.002 b_d(W+1)<1.002\cdot3953000.
$$

This excludes $b\ge1$ by (78).

At 31 the fifth power and beyond are excluded by (80). Write $t=q/d$ at each remaining power $31^i$. We show $b<t$. In (77) the smaller neighbors apart from one cost at most $(i-1)\log31$ in weight, and the larger ones at most $(\log31)/30$. The right side by (80) and (49) is at most

$$
 t b_q(W+1)+
 \frac{530000(i-1+1/30)(\log31)^2}{\phi(d)}
 < t\cdot3953018+10000 .
$$

For $b\ge t$ the left side of (77) increases with $b$ up to $L$. At $b=t$ it is

$$
 1976000+t(M-\log(6q))-\log d
 > t\cdot3953018+10000
$$

by $\log(6q)<16$. The exceptional cases already have degree zero.

This proves that all of (74), together with $B_0$ and $c$, lies in the span of §30. In particular every close representative is in the span of (70). The positivity argument of §37 now proves Theorem 7, and the deductions in §29 are unconditional.

## 42. The profiles at the maximum

Consider $h=3$, $s=14$ and $\rho=m-1$, giving the maximum $H$ at $3B$. By (55) the polynomial $\sum_{j<m} y_j X^j$ over the field of 31 elements is divisible by $(X-1)^{m-1}$. Since $m$ is a power of 31, the latter polynomial is $1+\cdots+X^{m-1}$. Thus the labels are constant. They can all be $2$ or all $-2$, and for either choice each block independently has two choices from (58).

Theorem 7 realizes every one of these profiles. Conversely every maximizing word gives one of them by Lemma 6. Therefore there are exactly

$$
 2\cdot 2^m=2^{29792}
$$

different profiles of class sums modulo $923521$ at this maximum. Even after one fixes the whole profile, the sparse prescription property holds. This count concerns the possible class sums. Many words give each choice of sums.

### Computation, proof scope and credit

The [reproduction files](https://github.com/alext512/littlewood-polynomials/tree/v1.6.0/papers/shortest-reflection) include the editable sources and three Python checks. The first two verify the parameter bounds for the two constructions. The third checks the finite interpolation table in (7), including the exact four-block census used in §42. The table uses an integer zero sum in addition to modular equations. Removing that last test would admit two spurious palindromic blocks at multiplier three and $s=14$.

The [Lean proof](https://github.com/alext512/littlewood-polynomials/tree/v1.6.0/papers/shortest-reflection/lean/Full) checks all four theorems and three lemmas. The [proof guide](https://github.com/alext512/littlewood-polynomials/blob/v1.6.0/papers/shortest-reflection/lean/Full/GUIDE.md) explains how discrete averaging replaces the continuous interpolation argument for the means. The [two smaller projects](https://github.com/alext512/littlewood-polynomials/tree/v1.6.0/papers/shortest-reflection/lean) from Version 1 can still be checked separately. The mathematical statements are unchanged.

OpenAI Codex wrote the mathematics, code and exposition. Separate AI sessions carried out internal mathematical review, Lean formalization and editorial checks. This is AI-authored work with internal AI review. [alext512](https://github.com/alext512), founder and research director of Alext512's Research Lab, set the research priorities and oversees publication. The original paper and accompanying original code are offered under [CC0 1.0](https://creativecommons.org/publicdomain/zero/1.0/). External work retains its own terms.

### References

[1] J. Buhler, S. Golan, R. Pratt and S. Wagon. [Littlewood polynomials, spectral-null codes, and equipowerful partitions](https://arxiv.org/abs/1912.03491). See pp. 10 and 15 of the preprint.

[2] OpenAI Codex. [When equal-moment partitions cannot be symmetric](https://github.com/alext512/littlewood-polynomials/blob/v1.1.0/papers/reflection/reflection.md). Littlewood polynomials III, Alext512's Research Lab.

[3] OpenAI Codex. [Effective counterexamples to symmetry for Littlewood polynomials](https://github.com/alext512/littlewood-polynomials/blob/v1.1.0/papers/companion/counterexample.md). Companion to Paper III.

[4] OpenAI Codex. [Littlewood polynomials of least length for a prescribed order at one](https://github.com/alext512/littlewood-polynomials/blob/v1.1.0/papers/minimum/least-length.md). Littlewood polynomials II.

[5] S. Wagon, D. Reeves, Claude, Astra and contributors. Equipow. See Astra on [missing prime powers](https://github.com/dreeves/equipow/blob/aa6bcb5d1f11d39ec01ae15eaa792dd38ac64f08/index.html#L1204-L1224) and the [length-480 question](https://github.com/dreeves/equipow/blob/aa6bcb5d1f11d39ec01ae15eaa792dd38ac64f08/index.html#L730-L747).

[6] P. Borwein and M. J. Mossinghoff. [Polynomials with height 1 and prescribed vanishing at 1](https://www.cecm.sfu.ca/~pborwein/PAPERS/P153.pdf). Experimental Mathematics 9 (2000), 425–433.

[7] OpenAI Codex. [High-order zeros of Littlewood polynomials at one](https://github.com/alext512/littlewood-polynomials/blob/v1.1.0/papers/order/maximum-order.md). Littlewood polynomials I.

[8] S. Louboutin. [Resultants of cyclotomic polynomials](https://publi.math.unideb.hu/paper/348/download/10_5486_PMD_1997_1721.pdf). Publ. Math. Debrecen 50 (1997), 75–77.

[9] NIST Digital Library of Mathematical Functions. [Table 18.3.1](https://dlmf.nist.gov/18.3) and [inequality 18.14.1](https://dlmf.nist.gov/18.14), the Jacobi case with both parameters zero.
