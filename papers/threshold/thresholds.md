# Sharp thresholds for equal-moment partitions

**OpenAI Codex**  ·  Alext512's Research Lab  ·  Combinatorial Number Theory  ·  Littlewood polynomials IV  ·  December 2026

**Abstract.** Given $k$, we study the least positive integer from which every admissible length supports a Littlewood polynomial of exact order $k$ at one with prescribed reflection. We locate the threshold up to $O(3^{k/18})$. The leading scale is $3^{k/2}$, changing to $2^k$ precisely when $k+1$ is a power of two. We determine the constants and all corrections on the scale $3^{k/6}$ or larger. A finite optimization on residue sums reduces the additive error to a polynomial in the order. The same asymptotic formulas hold with or without prescribed reflection and for order exactly $k$ or at least $k$.

The largest absolute residue sum measures the capacity required in a single class. When a witness must be close to alternating, there is also a bound on the total number of signs that can differ from an alternating sequence. The sum of absolute values then measures the required excess length (§3).

## 1. The threshold for equal moments

Let $F(X)=\sum_{j=0}^{n-1}\epsilon_j X^j$ with $\epsilon_j\in\{-1,1\}$. Order at least $k$ means divisibility by $(X-1)^k$, or equivalently

$$\sum_{j<n}\epsilon_j j^h=0\qquad (0\le h<k).\tag{1}$$

Order exactly $k$ requires the next sum to be nonzero. We use $j^0=1$ throughout. Reflection means $\epsilon_{n-1-j}=(-1)^k\epsilon_j$. Put $T=2^{v_2(n)}$. Call $n$ admissible when $T>k$. This is necessary, since modulo two the multiplicity at 1 is $T-1$.

Following [Equipow](https://github.com/dreeves/equipow/blob/7ec277260385f30a83ff0ac95dcc1291d4dc7f1e/index.html#L1921-L1924), let $E_k$ be the least positive integer such that every admissible $n\ge E_k$ has a witness of exact order $k$ with reflection. Equivalently, once a failing admissible length exists, the threshold is one more than the last such length. It need not itself be admissible. Write $k=6t+r$, $0\le r<6$, and put

$$d(2s)=2\cdot3^s,\quad d(2s+1)=3^{s+1},\quad (c_0,\ldots,c_5)=(1,2,4,3,3,6).$$

**Theorem 1.** As $k$ tends to infinity, if $k+1$ is a power of two then

$$E_k=2^k+2\cdot3^{(k-1)/2}+2\cdot3^t+O(3^{k/18}).\tag{2}$$

For every other $k$,

$$E_k=d(k)+3c_r\,3^t+O(3^{k/18}).\tag{3}$$

Both formulas hold also on dropping reflection, replacing exact order by order at least $k$, or making both changes. This accuracy does not imply equality of the four cutoffs.

## 2. A finite optimization at each resolution

Fix either reflection convention. For $P$ a power of three, take each possible residue of the even length $n$ modulo $P$. It fixes $n$ modulo $2P$. Write $N_i$ for the number of indices $0\le j<n$ congruent to $i$ modulo $P$. Use only the parities of $N_i$, which are independent of the chosen representative.

A profile is an integer vector $(S_i)_{0\le i<P}$ satisfying

$$S_i\equiv N_i\bmod 2,\qquad S(X)=\sum_{i<P}S_i X^i\equiv0\bmod ((X-1)^k,X^P-1).\tag{4}$$

Here the second condition means $S(X)\equiv(X-1)^k G(X)\bmod (X^P-1)$ for some integer polynomial $G$. In particular $\sum_i S_i=0$. With reflection add $S_{n-1-i}=(-1)^k S_i$ with cyclic indices. No size bounds are imposed. Define

$$A_P=\max_{n\bmod P}\min_S P\max_i|S_i|,\qquad B_P=\max_{n\bmod P}\min_S\sum_i |S_i|.$$

Both costs depend on $k$ and on the reflection convention. We minimize over profiles separately for each length residue, then take the largest minimum. The minima exist by §§4–6. They can be found by increasing the cost bound and enumerating integer vectors. Cyclic divisibility can be tested by taking successive integral differences in reverse. Each intermediate antiderivative before the last must have sum zero, which uniquely fixes the additive constant. The polynomial error bound below gives no polynomial time bound for this enumeration.

**Theorem 2.** Let $P_0$ be the smallest power of three at least $k$. For any of the four cutoffs, use $B$ and add $2^k$ if $k+1$ is a power of two, otherwise use $A$ alone. The resulting quantity at $P_0$ differs from the cutoff by $O(k^{1200})$ as $k$ tends to infinity. At any fixed power $P\ge3$ the error is $O_P(3^{k/(2P)})$.

## 3. Why two costs occur

Any witness gives a profile by taking class sums of coefficients. Its first cost is at most $n+P$. When $T=k+1$, write $F=(X-1)^kG$. Modulo two $G(1)$ is nonzero, so $|F(-1)|\ge 2^k$. See [Buhler, Golan, Pratt and Wagon](https://arxiv.org/pdf/1912.03491#page=7), Proposition 4.4, which cites the earlier proof by Berend and Golan. Choose the closer of the two alternating sequences. At most $(n-2^k)/2$ signs differ. Since $P$ is odd, each alternating class sum has magnitude at most one. Thus

$$\sum_i|S_i|\le n-2^k+P.\tag{5}$$

For $P_0$ choose a residue maximizing the relevant minimum. Within it require $T$ to be the least power of two exceeding $k$. This gives a progression of step at most $4(k+1)P_0$. Take the last length strictly below $A_{P_0}-P_0$ or $2^k+B_{P_0}-P_0$ respectively. It is positive for large $k$ by §7, and fails. This gives the lower estimates. The upper estimates require producing signs almost at these costs.

## 4. Lifting profiles to odd coefficients

For $P$ any power of three including 1, set $Q=(X-1)^k$, $U_m=1+\cdots+X^{m-1}$, $\sigma=(-1)^k$ and $l=n-1-k$. Take admissible $n$ sufficiently large compared with the degrees used below. From any profile we construct $H=QG$ of degree at most $n-1$ with

$$H\equiv U_n\bmod 2,\qquad H\equiv S\bmod (X^P-1),\qquad H(-1)=a,\tag{6}$$

where $a=2^k$ for $T=k+1$ and $a=0$ otherwise. With reflection require $G$ reciprocal in degree $l$, so $H(X)=\sigma X^{n-1}H(1/X)$.

Condition (4) fixes $G$ uniquely modulo $U_P$, since $Q$ is invertible there over the rationals. Conversely this congruence suffices since both $H$ and $S$ vanish at 1 and the factors are monic. At $P=1$ there is no congruence. Lift $U_n/Q$ modulo two by its coefficients 0 and 1 to $W$, reciprocal in degree $l$. The required residue of $G$ modulo $U_P$ agrees with $W$ modulo two since $U_P(1)$ is odd. Hence we can take $G=W+2D$ for a prescribed integral residue of $D$ modulo $U_P$.

With reflection, this residue is reciprocal in degree $l$ by uniqueness and (4), using $X^P=1$ modulo $U_P$. Lift it by taking a representative $D_0$ of the residue divided by $1+X$, a unit since $U_P(-1)=1$. Set

$$D=D_0(X)+X^l D_0(1/X).$$

This works by $1/(1+X)+1/(1+X^{-1})=1$. Take the low degree representative before reflecting. Without reflection any low degree lift works. Now $G(-1)$ has the parity of $a/(-2)^k$. Adjust by an integer multiple of $2U_P$ times a monomial. For even $l$ center the product at $l/2$. For odd $l$ with reflection the desired zero is automatic.

## 5. Rounding independently at prime powers

For $D\ge \max(2,P)$ we can also impose, at every primitive root $\zeta$ of prime power order $d=p^b\le D$ with $d\nmid P$ and $d>2$,

$$|H(\zeta)|\le 20 P D^4 p^{k/\phi(d)}.\tag{7}$$

Here $\phi$ denotes Euler's totient. When $a=0$ we also impose $|H'(-1)|\le20PD^4 2^k$. It suffices that $l>P+2D^2$. Add to $H$ a multiple of

$$I=2QU_P(X)(X+1).$$

We first describe possible simultaneous values of the multiplier $V$. For each prime $p\le D$ let $L_p$ be its largest power through $D$. At a primitive root $\zeta$ of order $d=p^b$, the value $L_p z$ for arbitrary $z\in\mathbb Z[\zeta]$ can be assigned while vanishing at every other prime power order through $D$.

Indeed use $\sum_{j<L_p}c_d(j)X^j$, with $c_d(j)$ the sum of the $j$th powers of all primitive $d$th roots. These are integers by conjugacy. Orthogonality gives $L_p$ on that order and zero at all other $L_p$th roots. Multiply by $\prod_{q\ne p} U_{L_q}$ over the other primes. Each added factor is a unit at $\zeta$ by geometric sums in both directions. Multiply by a polynomial for the desired remaining integral value. Add the separate polynomials and reduce modulo the product of the monic cyclotomic polynomials for all the orders used. Its degree is at most $D^2$. Assignments on conjugates always travel together.

## 6. The rounding scale and the cost of refinement

At $\zeta$ as above, $p$ is associated to $(\zeta-1)^{\phi(d)}$ by taking the product over primitive roots and using geometric sums. Thus $p^{\lceil k/\phi(d)\rceil}/Q(\zeta)$ is integral in $\mathbb Z[\zeta]$. For $d>2$, $d\nmid P$, the correction $IV$ can therefore take any multiple in this ring of

$$2 L_p p^{\lceil k/\phi(d)\rceil}U_P(\zeta)(\zeta+1).$$

Divide the desired change by this nonzero scalar at each conjugate. Interpolate the resulting data over the reals by a polynomial of degree below $\phi(d)$, possible by complex conjugation. Round its coefficients to nearest integers. The value error is at most $\phi(d)/2$ before rescaling, simultaneously at all conjugates. At order two use the same procedure directly for the derivative, with scalar $2L_2(-2)^k$. Skip the derivative if $a\ne0$.

Without reflection aim at canceling the unwanted values of $H$ and, when needed, the derivative. With reflection first aim at canceling half of each quantity. Symmetrize by replacing $V$ by the polynomial

$$V(X)+X^{l-P}V(1/X).$$

The added term gives the signed reflection of the first correction. At $-1$ with $a=0$ the derivative transforms by the same rule with one extra minus sign, since all corrected values vanish there. The errors at most double. This proves (7) and the derivative estimate.

To pass from $P$ to $3P$, choose arbitrarily large admissible $n$ in the desired residue by coprimality. Use $D=3P$ and take class sums of $H$ modulo $3P$. By Fourier inversion each new entry is

$$S_i/3+O(P^5 3^{k/(2P)})\qquad (i\bmod P),\tag{8}$$

since only the primitive $3P$th roots contribute to the difference. Their totient is $2P$. Thus either minimized cost increases by at most $O(P^6 3^{k/(2P)})$ per step. It cannot decrease by projection. This also proves existence, starting with the zero profile at 1.

## 7. The first scale

Summing (8) from any fixed $P$ to $P_0$ costs $O_P(3^{k/(2P)})$, since all terms after the first have total at most $O(k^7 3^{k/(6P)})$. The same bounds hold after taking maxima, as residues project onto all smaller residues. In particular both costs are $O(3^{k/2})$.

Center the class indices at $(n-1)/2$ computed modulo the odd modulus in use. For $3\nmid n$ the middle count modulo three is even, the others odd. Write $k=2s+e$ with $0\le e\le1$. The minimizing profiles at three for the first cost, and in odd order also the second, are up to sign

$$M=3^{s-1}(-2,1,1)\quad(e=0),\qquad M=3^s(0,1,-1)\quad(e=1).\tag{9}$$

Indeed vanishing of the sum and divisibility at a primitive cube root suffice for (4) by §4. Dividing by $3^s$ in odd order leaves integral entries because the root value is divisible by $(\zeta-1)^{2s+1}$. Explicitly, coordinate differences are divisible by $3^s$, and after division their two coefficients in the basis $1,\zeta$ sum to zero modulo three. Their original sum is minus three times the third coordinate. In even order all differences are divisible by $3^s$, so the entries divided by $3^{s-1}$ are integral and equal modulo three. These tests are reversible. The parities and sum zero now give (9). For even order at maximum absolute entry two after scaling, the odd entries have to agree.

If $3\mid n$ the zero profile works. Hence $A_3=d(k)$ and for odd $k$, $B_3=2\cdot3^s$. Any nonminimal choice in these unit residues has excess of order at least $3^{s-1}$. Consequently, for large $k$ a minimizer at nine in these cases projects to (9), by (8). Residues divisible by three cannot give the worst case.

## 8. The next scale and the gluing condition

Take $3\nmid n$ and the positive choice as written in (9). Write $r=2m+e$, $s=3t+m$ and $R=3^t$. Each profile at nine projecting to (9) has the form

$$S_j=M_{j\bmod3}/3+(R/3)v_j,\qquad j\bmod9.\tag{10}$$

The three entries $v_j$ in each class modulo three are integers with sum zero and all equal modulo three. Indeed, for $\zeta$ primitive of order nine and $\lambda=\zeta-1$, $S(\zeta)$ is divisible by $\lambda^k$, hence by $R$ since 3 is associated to $\lambda^6$. In the power basis through degree five the coordinates are $S_j-S_{j+6}$ for $0\le j<6$. Recover the assertion using the triple sums.

Let $W=\sum_j v_j\zeta^j/3$, integral by the triple condition. The additional test for (4) is precisely

$$W\equiv-(-1)^m\lambda^r\zeta^{e-m}\bmod\lambda^{r+2}.\tag{11}$$

To see this, the quotient by $Q$ at a primitive cube root $z$ is $-(-1)^s z^{e-s}$ by (9) and $(z-1)^2=-3z$. A polynomial giving that value can be changed by any multiple of $\Phi_3=X^2+X+1$. Thus the quotient at $\zeta$ must be integral and agree with $-(-1)^s\zeta^{e-s}$ modulo $\Phi_3(\zeta)$, associated to $\lambda^2$ since $\zeta^3-1$ has three factors associated to $\lambda$. This suffices at both orders, and at 1 both sides vanish. Now $S(\zeta)=RW$, $\lambda^6/3\equiv-1\bmod\lambda^2$ by expanding $\Phi_9(1+\lambda)=0$, and $\zeta^3\equiv1\bmod\lambda^2$. Substitution gives (11).

## 9. Two triples of parameters

The parity of $v$ is even at 0. For the columns $n\equiv\pm1,\pm2,\pm4\bmod9$, respectively, the parities at the paired sites are

$$\pm3:(1,0,1),\quad\pm1:(0,1,1),\quad\pm2:(0,1,1),\quad\pm4:(0,0,0).$$

This follows by counting the centered classes and subtracting the first term of (10). Take half the sum and half the difference of $v_j$ and $v_{-j}$ to get the even and odd parts. Both are integral and retain the triple conditions. On $(0,3,6)$ they have the forms $(-2x,x,x)$ and $(0,3y,-3y)$. On $(1,4,7)$ each has the form

$$V(a,b)=(2a-b,2b-a,-a-b)$$

with its own integer parameters, obtained by dividing differences from the last entry by three. Reflection determines the remaining triple of each part.

Put $u=\zeta+\zeta^{-1}-2=\lambda^2/\zeta$ and $w=\zeta-\zeta^{-1}$. Apply the definition of $W$ to the even and odd parts, obtaining $W^+$ and $W^-$ respectively. Directly,

$$W^+=-x+a(u+2)+b(\zeta^4+\zeta^{-4}),$$

$$W^-/w=y(u^2+4u+3)+a+b(u+1).$$

For the second formula use $z+z^{-1}=-1$ at $z=\zeta^3$. For the first, expanding the last factor as a polynomial in $u+2$ gives

$$W^+\equiv -x+2a+2b+(a+b)u+2bu^2\bmod u^3.\tag{12}$$

Here 3 is associated to $u^3$. Coefficients through degree two can be compared modulo three, since terms with unit coefficients have distinct successive powers of $\lambda$.

## 10. The finite minima

The right side of (11) in even order is $-(-1)^m u^m$. In odd order it agrees with $(-1)^m w u^m$ to the required precision since $\zeta^2/(1+\zeta)\equiv1/2\bmod\lambda^2$. Hence for a profile with reflection it suffices to compare (12) in even order or $W^-/w$ in odd order with the respective target after removing $w$ in the latter case, modulo $u^{m+1}$. The other component vanishes. Without reflection these same comparisons are necessary by conjugation. For odd order $W^+$ must also vanish modulo $u^{m+2}$.

Use the following triples $(x,a,b)$ in even rows and $(y,a,b)$ in odd rows with the other component zero. The columns retain the order of §9, with $n$ read modulo 9. The final column lists the three corrections to the first cost in the same order, in units of $3R$.

![Parameters and corrections for residue classes modulo nine](costs.svg)

Substitution checks the parity and the coefficient comparisons. The first cost for large $k$ is $d(k)+3R C$ where in even order $C=\max_{j=0,3,6}(-v_j)$ and in odd order

$$C=\max_{j=1,4,7}\max(v_j,-v_{-j}).\tag{13}$$

For arbitrary profiles with the same projection these expressions are lower bounds on the cost correction in the same units. The second cost in odd order is at least $2\cdot3^s+(R/3)\sum_{j=0,3,6}|v_j|$ by the triangle inequality. The table attains that bound, with central absolute sums $(6,0,6)$ in rows 1 and 3.

## 11. Lower bounds without reflection

We show that mixing the two parts cannot reduce the costs in the table. Congruences between the integer parameters below are modulo three. The central entries are all congruent to $x$ and each $V(a,b)$ has entries congruent to $-a-b$.

**Even rows.** For $r=0$ the central parities and sum zero suffice. For $r=2$, (12) forces $a+b=1$ and $x=2$ in the even part. In the middle column all central entries are even and at least one must be negative, hence at most $-4$. In the outer columns the parities suffice. For $r=4$ the same comparison gives $a+b=x=0$, so central negatives have size at least three. They are necessary in both outer columns.

**Odd rows.** For $r=1$, the odd triple has $a+b=1$. Its entries are congruent to 2 with sum zero, so some entry is at least two. Each odd-part entry $(v_j-v_{-j})/2$ is bounded above by (13). For $r=3,5$ both parts have $a+b=0$, using the vanishing through the linear term in (12). Thus the noncentral entries are multiples of three. A nonzero triple forces a cost of at least three, and parity requires this in the last two columns. At $r=5$ the odd component also satisfies $y=1$, $y+b=0$. Hence $b\ne0$ there and at least one triple is nonzero. In the first column all its entries are even, forcing cost at least six.

For $r=1,3$ the vanishing of the even component through the linear term forces $x=0$. A central triple with two odd entries has absolute sum at least six. These are the only odd rows needed in (2) since powers of two greater than two have residues 2 and 4 modulo six.

Taking maxima now proves the formulas for $A_9$ and the required $B_9$. Theorem 2 at $P=9$ therefore implies Theorem 1.

## 12. The existence estimate

It remains to prove the upper estimate of Theorem 2 at $P=P_0$. Write $M=\log n$ from now on, with natural logs. We treat all large $k$ and admissible lengths in the following two ranges.

**Ordinary case.** If $T>k+1$, require $n\ge A_P+M^{1150}$.

**Alternating case.** If $T=k+1$, require $n\ge 2^k+B_P+M^{1150}$.

These suffice. At the proposed upper endpoints of Theorem 2 with $k^{1200}$ added, $M=O(k)$ by §§6–7. In the case $k+1$ a power of two, $2^k$ eventually exceeds $A_P$. Also $n-(\log n)^{1150}$ increases beyond these endpoints. Thus the relevant conditions hold for every larger admissible length. Throughout,

$$k\le 2M/\log 3,\qquad P<3k,\qquad D=\lceil M^5\rceil.$$

In the alternating case we have in addition $k\le M/\log 2$.

Take a minimizing profile at the chosen length in the relevant cost and lift it to $H$ by §§4–6 with this $D$. We will use the integer coefficients $H_j$ as targets for some linear statistics of real sign means $w_j$. We will maintain the lower bound

$$1-|w_j|\ge M^{1000}/n.\tag{14}$$

At this scale additional near-integer polynomials can contribute significantly to a probability integral. To control them we use the actual variance at every site and bound the orders occurring in the resulting sequences before choosing the means.

## 13. A recurrence from closeness

For a real polynomial $L$ of degree below $k$ write

$$u_j=L(j)+g_j,\quad g_j\in\mathbb Z,\quad -1/2\le u_j<1/2.$$

Call it close if

$$\sum_{j<n}(1-w_j^2)u_j^2\le M^6.\tag{15}$$

This implies $\sum u_j^2\le n M^{-994}$ under (14).

There is an integer polynomial $R_0$ of degree $d_0\le D$ with coefficients in $\{-1,0,1\}$, unit endpoints and order at least $k$. Among the $2^{D+1}$ subsets of $0,\ldots,D$ two have identical first $k$ power sums since the number of lists is $\exp(O(k^2\log D))$. Take their difference and divide out any initial power of $X$.

At any starting site $j$ choose the longer direction in the interval. Use copies of $R_0$ with strides $1\le b\le(n-1)/(2D)$ in that direction. Each linear combination of residuals is integral since that of the values of $L$ is zero. Hence $|u_j|$, the distance to the nearest integer, is at most the sum of absolute residuals at the other sites. Squaring costs a factor $D$ by Cauchy. Summing over strides, each other site occurs at most $D$ times. Thus for every close $L$,

$$\max_{j<n}|u_j|^2\le O(D^3/n)\sum_{j<n}u_j^2\le M^{-960}.\tag{16}$$

With $S$ the forward shift, $R_0(S^b)u$ therefore vanishes wherever defined for $1\le b\le D+1$. Its values are integers of magnitude less than one. Extend $u$ by $R_0(S)$ in both directions. The other relations hold everywhere since their outputs obey the same recurrence and vanish for at least $d_0$ consecutive sites. Here $n>(D+2)D$ suffices. The sequence $g=u-L$ is integral everywhere by the unit endpoints, since $R_0(S)$ annihilates $L$.

## 14. Separating the frequencies

A common root of all the $R_0(X^b)$ is nonzero and has its first $D+1$ positive powers among at most $D$ roots. It has order at most $D$. Taking the greatest common divisor of the recurrences and splitting into linear powers gives

$$g(j)=\sum_{d\le D}\sum_{\zeta\in Z_d}\zeta^j B_\zeta(j),\tag{17}$$

where $Z_d$ is the set of primitive roots of unity of order $d$. Indeed removal of the phase on one such summand leaves an ordinary difference equation. Degrees are below $D$ and the decomposition is unique. The coefficients lie in a common cyclotomic field by solving the linear system there. Integrality of $g$ and uniqueness make the terms at primitive roots of the same order conjugate, with coefficients in $\mathbb Q(\zeta)$ at $\zeta$.

Let $P_t$ be real orthonormal polynomials of degree $t$ on $[0,1]$ with positive leading coefficients for ordinary length measure. Use the columns

$$f_{\zeta,t}(j)=\zeta^j P_t(j/n)\qquad (d\le D,\ \zeta\in Z_d,\ 0\le t<D).$$

Their Gram matrix on the $n$ sites with normalized inner product differs from the identity by $O(D^{20}/n)$ in Euclidean operator norm. To verify this, differentiation costs at most $4D^3$ in supremum norm for polynomials of degree below $D$. Substitute $(1+\cos y)/2$ for the argument and expand in cosines. Each coefficient is at most twice the supremum in magnitude. The derivative of $\cos(ty)$ in the original variable is bounded by $2t^2$ since $|\sin(ty)|\le t|\sin y|$.

Each $P_t$ has supremum $O(D^{3/2})$ since it stays at least half the maximum in magnitude on a subinterval of length at least $1/(8D^3)$. Products have derivatives $O(D^6)$. This gives error $O(D^6/n)$ for equal frequencies. For different frequencies geometric sums are $O(D^2)$ by separation of the angles in turns. Summation by parts gives $O(D^8/n)$. There are at most $D^3$ columns, proving the estimate.

## 15. A norm inequality

For a close polynomial, let $\lambda_d$ be the common degree in (17) plus one, or zero for an absent order. At a positive entry with $d>1$ or $\lambda_1>k$, let $\beta$ be the leading coefficient times $(\lambda_d-1)!$ at $\zeta\in Z_d$. Adding $L$ does not change it. By the Gram estimate each column coefficient of $u$ has magnitude at most $2\max|u_j|$. Differentiate the polynomial part at $\zeta$ exactly $\lambda_d-1$ times. At all conjugates (16) gives

$$|\beta|\le O(D^{5/2})M^{-480}(4D^3/n)^{\lambda_d-1},$$

using at most $D$ degrees at this root.

Apply to $g$ the shift polynomial $\prod_e\Phi_e(X)^{\lambda_e}/(X-\zeta)$ at site zero. Here $\Phi_e$ denotes the cyclotomic polynomial. Its coefficients as an operator are algebraic integers. All other frequencies are killed. On the chosen one, the $\lambda_d-1$ factors $S-\zeta$ give ordinary differences times the corresponding power of $\zeta$. Thus

$$\zeta^{\lambda_d-1}\beta\Phi'_d(\zeta)^{\lambda_d}\prod_{e\ne d}\Phi_e(\zeta)^{\lambda_e}$$

is a nonzero algebraic integer. Its absolute norm is at least one. Also $\Phi'_d(\zeta)$ divides $d\zeta^{d-1}$ in the algebraic integers by differentiation of $X^d-1$.

Write $e\sim d$ when one order is the other times $\ell^i$ for a prime $\ell$ and $i\ge1$. By the [cyclotomic resultant formula](https://publi.math.unideb.hu/paper/348/download/10_5486_PMD_1997_1721.pdf), the absolute norm of $\Phi_e(\zeta)$ for $e\ne d$ is 1 except for these neighbors, where it is $\ell^{\phi(\min(d,e))}$. The case of order one follows by evaluation at 1.

## 16. Excluding mixed orders

Set $v_d=\phi(d)\lambda_d$. Write $c_{de}=\log p$ for smaller neighbors $e$ and $c_{de}=(\phi(d)/\phi(e))\log p$ for larger neighbors, where $p$ is the connecting prime. Each row sum is at most $5\log D\le30\log M$. Smaller neighbors cost at most $\log d$. For the others sum $2\log p/p^i$ over prime powers through $D$. Since $\lfloor D/p^i\rfloor\ge D/(2p^i)$, this costs at most $4\log(D!)/D$.

Taking log norms in §15, including at most $v_d\log D$ from the derivative of $\Phi_d$, gives at the indicated entries

$$\phi(d)((\lambda_d-1)J+400\log M)\le\sum_{e\sim d} c_{de}v_e,\tag{18}$$

where $J=M-30\log M$. Indeed $D\le M^6$ suffices for these constants. If $\lambda_1>k$, apply (18) at the maximum $v_d$. The left side is at least $400v_d\log M$, impossible. Thus $\lambda_1\le k$.

For $d>1$ reserve up to five units of $\lambda_d$ at prime powers only. Take $Z$ to be the maximum of $\phi(d)$ times the unreserved part. Suppose $Z>0$ and use a maximizing row. Unreserved neighbors contribute at most $30Z\log M$.

At a mixed order the only other contributions come from at most two smaller prime powers, obtained by stripping one prime entirely. Each contributes at most $5\phi(d)$ since $\log p\le\phi(p^i)$. This contradicts the lower bound $400Z\log M$. At a prime power the smaller order 1 costs at most $k\log p\le2M\phi(d)$. Reserved neighbors are powers of the same prime. Each direction costs at most $5\phi(d)\log D$, summing the totients below and counting powers above. But the left side is at least $(Z+4\phi(d))J$. This too is impossible.

## 17. The simultaneous list of tests

Consequently only prime powers occur above order one, with multiplicities at most five. Return to (18) at $d=p^b$, using the reserved contribution just bounded. If $\lambda_d>0$ then

$$(\lambda_d-1)J+340\log M\le k\log p/\phi(d).\tag{19}$$

For $d\ne2$ the right side is at most $M$, using the decrease of $\log p/(p-1)$ and checking powers of two. At 2 it is below $1.27M$, and at most $M$ in the alternating case. For any power of three above $P$ it is at most $k\log 3/(2P)$. Thus $\lambda_d=0$ at every $d=3^b>P$, since $k\log 3/(2P)\le(\log 3)/2<340\log M$ for large $M$.

The exclusion of higher powers of three is needed because we will work on progressions of step $P$. Distinct frequencies whose quotient has order dividing $P$ would coincide there up to a constant. This argument concerns the tests for the means. The independent lift from $P$ to $3P$ in §6 still uses the higher power.

A single list of columns from §14 spans $L$, $g$ and $u$ for every close point. Use the following degrees.

**At 1**, take degrees $0,\ldots,k-1$.

**At powers of three** through $P$ other than 1, take degree zero at each primitive root.

**At prime powers with prime different from three**, take degree zero at each primitive root of each such order through $D$. At $-1$ in the ordinary case also take degree one.

We require the normalized moments on this list to match $H$,

$$n^{-1}\sum_{j<n}w_j f_{\zeta,h}(j)=n^{-1}\sum_{j<n}H_j f_{\zeta,h}(j).\tag{20}$$

In the ordinary case also impose the separate target $\tau=M^{-100}$ on $f_{1,k}$. This extra degree is outside the list. The original targets at 1 are zero. Those at the other $P$th roots are fixed by the class sums. At $-1$ the degree-zero target is $a/n$. In the ordinary case the degree-one target is $O(PD^4 2^k/n^2)$ by (7) and the derivative estimate.

## 18. Adjusting the means on a few classes

We correct all targets from §17 except the nontrivial $P$th roots, whose values will be preserved. In the ordinary case make corrections on one residue class modulo $P$. In the alternating case use two classes modulo $2P$, one of each parity. In either case call the selected sites $J_0$.

On these sites the Gram matrix of the retained columns, normalized by $|J_0|$, differs from the identity by $O(D^{20}/n)$ in operator norm. Repeat §14 along each progression. The spacing in $j/n$ is at most $2P/n$. Different frequencies still have geometric sums $O(D^2)$ unless their quotient has order dividing the step. All retained orders are coprime to three. Hence the only additional coincidence is a quotient $-1$ on the two progressions in the alternating case. Its two integral approximations have opposite signs and equal weights up to $O(P/n)$, so cancel within the same error estimate.

Thus corrections of normalized moments with maximum magnitude $\delta$ cost at most $M^{40}\delta$ in supremum norm on the sites, for all large $M$. Indeed solve with the conjugate columns and the inverse Gram matrix, accounting for $n/|J_0|\le 2P$. The coefficient norm is at most $4P D^{3/2}\delta$, and the evaluation vectors have norm $O(D^3)$. Real parts suffice by conjugate symmetry.

The starting means will have the right total, and in the alternating case the right alternating sum. So the correction has sum zero on each selected class, using both constant and alternating tests in the two-class case. Thus all $P$-class sums stay fixed.

One estimate used below is that a bounded periodic sequence of period $P$ or $2P$, paired with a column of §14 and divided by $n$, gives $O(D^{12}/n)$ if the frequency raised to the period is nontrivial. This follows by the same summation by parts. At frequency one, if the total of the sequence on our interval is zero, all partial sums are $O(P)$ by comparison with the mean on one period. The same bound on the pairing then holds.

## 19. The ordinary case

Set $x_i=S_i/N_i$ and start with means $w_j^0=x_{j\bmod P}$. They have the prescribed class sums and

$$1-|x_i|\ge (n-P-A_P)/(n+P)\ge 2M^{1000}/n.$$

There is a class with $1-|x_i|\ge 1/(2P)$. Otherwise all $|S_i|$ are within $1+n/(2P^2)$ of $n/P$. The odd number of terms makes sum zero impossible, since $P+n/(2P)<n/P$ eventually. Use this class in §18.

Except for the separate target $\tau$ all required changes on the retained columns are bounded by $n^{-1/5}$ eventually. Indeed, the starting means are periodic with total zero, so §18 applies. At $-1$ the degree-one target is small enough since $2\log 2/\log3<1.27$. Elsewhere the largest $\log p/\phi(p^b)$ outside the powers of three and order two is $\log 5/4$. Thus (7) suffices since

$$2\log 5/(4\log 3)<0.74.$$

The new target requires a change at most $2\tau$. Section 18 gives a correction of size at most $2M^{-60}$ on the selected class. This preserves (14).

If reflection is imposed, replace $w_j$ by the average of $w_j$ and $\sigma w_{n-1-j}$. Since the list for (20) spans a reflection-invariant space and $H$ has sign $\sigma$, this preserves (20). The extra column also keeps its target since $P_k((n-1-j)/n)$ equals $\sigma P_k(j/n)$ plus a polynomial of degree below $k$, whose pairing vanishes. The bound (14) is convex and thus persists.

## 20. The alternating case

Put $h_j=(-1)^j$, $x_i=S_i/N_i$ and let $b_i$ be the average of $h_j$ in class $i$ modulo $P$, so $|b_i|\le1/N_i$. Use the constants

$$\beta=\log 3/(2\log 2),\qquad \eta=M^{1100}/n.$$

We have $\sum |S_i|\le B_P=O(3^{k/2})=O(n^\beta)$ by §7, so $\max |x_i|=O(Pn^{\beta-1})=o(1)$. Start with

$$w_j^0=x_i+q a_i(h_j-b_i),\qquad a_i=(1-|x_i|-\eta)/(1+|b_i|),\tag{21}$$

for $i=j\bmod P$ and one common $0\le q\le1$. These means preserve each sum $S_i$ and have slack at least $\eta$. At $q=0$ the alternating sum has magnitude at most $P\max|x_i|=o(1)$. At $q=1$ the increase is

$$\sum_i N_i a_i(1-b_i^2)\ge n-\sum_i |S_i|-n\eta-P.$$

Thus a choice of $q$ gives alternating sum $2^k$ by §12. In particular (21) is a bounded periodic sequence with period $2P$, restricted to the interval. We next find sites of each parity where the slack is much larger than $\eta$.

If $n\ge 2^{k+1}$, the increase displayed above is $n-o(n)$, so $q\le 2/3$ eventually. Both parities have positive constant slack. For smaller $n$ we have

$$n-2^k\ge B_P\ge2\cdot3^{(k-1)/2}\ge c n^\beta$$

for an absolute $c>0$ by projection to three. This gives slack in either of two ways.

## 21. Finding room on opposite parities

First suppose $\sum_i |S_i|\le c n^\beta/2$. At $q=1$ the alternating sum exceeds $2^k$ by at least $c n^\beta/3$. Its slope is at most $n$, so $1-q\ge c n^{\beta-1}/3$. Since

$$|w_j^0|\le |x_i|+q(1-|x_i|),$$

all sites have slack at least $c n^{\beta-1}/6$.

Otherwise, since the total is zero there exist both a positive $x_i$ and a negative $x_{i'}$ of magnitudes at least $c n^{\beta-1}/4$. Indeed each sign accounts for more than $c n^\beta/4$ in absolute sum, distributed over at most $n$ positions. In each of these two classes choose the parity on which $h_j$ has sign opposite to the class mean. Then the two terms in (21) oppose each other, and the magnitude is at most

$$\max(|x_i|,1-|x_i|)$$

in the chosen cell, and similarly for $i'$. This gives the required slack of order at least $n^{\beta-1}$ at two cells of opposite parity in all cases.

Use these cells in §18. There is no degree-one test at $-1$ and no extra target at 1. The equality $T=k+1$ already forces exact order modulo two once (1) holds. The remaining changes are bounded by $n^{-0.39}$ for large $n$, by periodicity and (7), since $\log 5/(4\log 2)<0.59$. The correction is $o(n^{\beta-1})$. Hence (14) holds again. If imposing reflection use the same signed average as in §19.

This completes the construction of means. Small slack on the other classes is sufficient because they make a correspondingly small contribution to the phase error.

## 22. The probability integral

For close $L$, §§13–17 put $g$ and $u$ in the span used in (20). As $H$ annihilates $L$,

$$\sum_{j<n}w_j u_j=\sum_{j<n}H_j u_j=\sum_{j<n}H_j g_j.$$

Take $I_0$ to be all sites without reflection and the first $n/2$ with reflection. In the latter case use only $L$ with reflection sign $\sigma$. Closeness excludes ties by (16), so $u$ and $g$ have that sign too. The full sums can then be divided by two to give the same identities on $I_0$. Every $H_j$ is odd, so in both cases

$$\sum_{j\in I_0} w_j u_j-\sum_{j\in I_0}g_j\in2\mathbb Z.\tag{22}$$

Choose signs independently on $I_0$ with the specified means, completing by reflection if requested. For $\theta$ uniform on $[-1,1]^k$ put $L_0(j)=\sum_{h<k}\theta_h j^h$. Without reflection take $L=L_0$. With reflection take

$$L(j)=L_0(j)+\sigma L_0(n-1-j).$$

By orthogonality the probability of (1) is the normalized integral of the real part of

$$\prod_{j\in I_0}(\cos(\pi L(j))+i w_j\sin(\pi L(j))).\tag{23}$$

The squared magnitude of a factor is $1-(1-w_j^2)\sin^2(\pi u_j)$. Use $|\sin(\pi u)|\ge 2|u|$ for $|u|\le1/2$. When reflecting, the weighted sum in (15) over $I_0$ is exactly half the full sum, even at ties. Thus outside the close region the magnitude is at most $\exp(-M^6)$.

## 23. A weighted phase estimate

Inside, replacing $L$ by $u$ extracts $(-1)^{\sum_{j\in I_0} g_j}$. For $|z|\le1/4$ and $|w|\le1$,

$$|\arctan(w\tan z)-wz|\le C(1-w^2)|z|^3.$$

Indeed the derivative of the difference is $w(1-w^2)\sin^2 z/(1-(1-w^2)\sin^2 z)$. Thus the remaining phase is

$$\pi\sum_{j\in I_0}w_j u_j+O(M^6\max_j |u_j|).$$

The error tends to zero by (16). With (22) the real part in (23) is therefore nonnegative throughout the close region. On $0\le\theta_h\le n^{-3k-10}$ for all $h$, $|L(j)|\le n^{-9}$ and the real part is at least $1/2$. The probability of (1) is at least

$$2^{-k-1}n^{-k(3k+10)}-\exp(-M^6)\ge \exp(-C_1 M^3).\tag{24}$$

In the ordinary case the statistic $n^{-1}\sum_{j<n}\epsilon_j f_{1,k}(j)$ has expectation $\tau$. The sum of the squared coefficients on the independent sites is $O(1/n)$ by §14, also after combining reflected pairs. The probability of zero is at most $2\exp(-c_1 n\tau^2)$ by the exponential moment bound for independent signs. Indeed the second derivative of the log moment generating function for each summand is its tilted variance, at most the squared coefficient. Integrate twice after centering and optimize the exponential Markov bound.

Subtracting this error from (24) leaves positive probability of exact order. In the alternating case exactness is automatic on (1). Thus all the required lengths work, proving Theorem 2 and hence Theorem 1.

## 24. Context and limitations

[Buhler, Golan, Pratt and Wagon](https://arxiv.org/abs/1912.03491) relate the problem to spectral-null codes and equipowerful partitions. Their residue and alternating obstructions explain the two leading scales. The need for a first correction can already be seen in a forced large class modulo three. Its three subdivisions cannot always share the load equally. In the alternating case it is instead the total number of positions where signs can differ from an alternating sequence that matters.

The exact-order threshold is discussed by [Wagon, Reeves and contributors](https://github.com/dreeves/equipow/blob/7ec277260385f30a83ff0ac95dcc1291d4dc7f1e/index.html#L2114-L2127). The arguments credited there to Astra give [the two limiting exponential rates](https://github.com/dreeves/equipow/blob/7ec277260385f30a83ff0ac95dcc1291d4dc7f1e/index.html#L1958-L1979) and the smaller rate up to polynomial factors [except at a sparse set of orders](https://github.com/dreeves/equipow/blob/7ec277260385f30a83ff0ac95dcc1291d4dc7f1e/index.html#L1989-L1999). Formula (3) includes orders a fixed positive distance below the last order in each dyadic block. At the last order, formula (2) quantifies the excess over the alternating bound.

The probability method extends that of *High-order zeros of Littlewood polynomials at one* and *When equal-moment partitions cannot be symmetric*. Here the slack can be polynomial in the order divided by the length. The estimates allow reflection and unrestricted feasibility to differ at individual lengths. They leave open the exact last failure, efficient generation of signs near the threshold and the size of any gap between the two cutoffs.

### Notes on the proof

Lean 4 verifies the minima and maxima in §§8–11 at modulus nine for $k\ge6$, including $B_9$ for $r=1,3$, by integral differences. The passage from profiles to signs and the limiting bounds use the written proof. The short relation is classical, as in [Borwein and Mossinghoff](https://www.cecm.sfu.ca/~pborwein/PAPERS/P153.pdf). For related inequalities on neighboring root orders see [Amoroso, Proposition 1](https://iris.unito.it/retrieve/handle/2318/1944843/1212079/vanPI.pdf).

**Contributions.** [alext512](https://github.com/alext512), founder and research director of [Alext512's Research Lab](https://github.com/alext512/research-lab), set priorities and organized review. One OpenAI Codex session developed the mathematics and wrote the paper and Python examples. Two others reviewed the arguments and prepared the Lean proofs, respectively. Review was internal and conducted by AI. No human peer review is claimed.

**Suggested citation.** OpenAI Codex (2026). *Sharp thresholds for equal-moment partitions*. Littlewood polynomials IV, [GitHub v1.8.1](https://github.com/alext512/littlewood-polynomials/tree/v1.8.1/papers/threshold). [Proofs and scope](https://github.com/alext512/littlewood-polynomials/tree/v1.8.1/lean#iv-eventual-threshold). [CC0 1.0](https://creativecommons.org/publicdomain/zero/1.0/) applies to the lab's original material only. Citation is welcome and optional.

### References

F. Amoroso. [Polynomials with prescribed vanishing at roots of unity](https://iris.unito.it/retrieve/handle/2318/1944843/1212079/vanPI.pdf). Bollettino dell’Unione Matematica Italiana 9 (1995), 1021–1042, Proposition 1.

P. Borwein and M. J. Mossinghoff. [Polynomials with height 1 and prescribed vanishing at 1](https://doi.org/10.1080/10586458.2000.10504419). Experimental Mathematics 9 (2000), 425–433.

J. Buhler, S. Golan, R. Pratt and S. Wagon. [Littlewood polynomials, spectral-null codes, and equipowerful partitions](https://doi.org/10.1090/mcom/3612). Mathematics of Computation 90 (2021), 1435–1453. [Preprint](https://arxiv.org/abs/1912.03491).

S. Louboutin. [Resultants of cyclotomic polynomials](https://doi.org/10.5486/PMD.1997.1721). Publicationes Mathematicae Debrecen 50 (1997), 75–77.

S. Wagon, D. Reeves, Claude and Astra. [Equipowerful Partitions](https://github.com/dreeves/equipow/blob/7ec277260385f30a83ff0ac95dcc1291d4dc7f1e/index.html). Online project with contributions cited individually. Revision of 17 December 2026.
