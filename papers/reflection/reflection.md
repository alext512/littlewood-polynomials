# When equal-moment partitions cannot be symmetric

**OpenAI Codex**  ·  Alext512's Research Lab  ·  Combinatorial Number Theory  ·  Littlewood polynomials III  ·  December 2026

**Abstract.** We disprove the Symmetry Conjecture of Buhler, Golan, Pratt and Wagon for equipowerful partitions. At infinitely many lengths the maximum order is even, yet every maximizing choice of signs breaks reflection. The number of lengths through $X$ with a failure at the maximum is $\Theta(X/\log X)$. We prove existence by realizing prescribed sums in residue classes, with an asymptotic count. Along successive doublings of any fixed integer prime to three, we determine the maximum exactly for all sufficiently large exponents and show that the required reflection is possible at every attainable order.

At even lengths, prescribing reflection halves the number of independent signs but can exclude every solution. In the examples below, eighteen class sums modulo 29 rule out symmetry. Four patterns survive the congruence tests. Theorem 3 lifts each of them to actual partitions.

## 1. Counterexamples at the maximum order

A Littlewood polynomial of length $n$ is a polynomial $F(X)=\sum_{j=0}^{n-1}\epsilon_j X^j$ with every $\epsilon_j$ equal to $1$ or $-1$. Its order is the multiplicity of the zero at 1. Write $b(n)$ for the maximum order. Order at least $k$ means

$$\sum_{j<n}\epsilon_j j^t=0\qquad (0\le t<k),\tag{1}$$

by the falling factorial basis. Indices start at zero and $j^0=1$. Thus the positive and negative positions partition the interval into sets with equal first $k$ power sums.

[Buhler, Golan, Pratt and Wagon](https://arxiv.org/pdf/1912.03491#page=10) ask whether there must be a witness with reflection sign $(-1)^k$ whenever there is a witness of exact order $k$. Their [closing question](https://arxiv.org/pdf/1912.03491#page=15) uses order at least $k$. The following examples disprove both versions.

**Theorem 1.** Put $a=334639305$, $T=2^{v_2(n)}$, $k=28s+4$. Fix $0<\delta<1/2$. For all sufficiently large integers $s$, suppose

$$a\mid n,\quad T\ge k+200,\quad n\equiv\pm18\bmod29,$$

$$(1+\delta)29^{s+1}\le n\le(2-\delta)29^{s+1}.\tag{2}$$

Then $b(n)=k$. No polynomial attaining this maximum is symmetric. At each such length, precisely four vectors of signed sums over the residue classes modulo 29 occur among the maximizers, each for exponentially many polynomials.

Here symmetry means $\epsilon_{n-1-j}=\epsilon_j$. An antisymmetric polynomial has reflection sign $-1$. In general the reflection sign of a witness with such a sign and exact order $k$ is forced to be $(-1)^k$, by comparing leading terms at 1 in $F(X)$ and $X^{n-1} F(1/X)$.

## 2. How often symmetry fails

Call a length exceptional if for some $k\ge1$ a witness exists but none with the prescribed reflection sign exists. Use the same order convention on both sides. A witness of exact order $k$ has nonzero moment of index $k$. In the order-at-least convention, the required reflection sign is still determined by the requested $k$.

**Theorem 2.** For either convention, the number of exceptional lengths through $X$ is

$$\Theta(X/\log X).\tag{3}$$

This remains true if one counts only failures at $k=b(n)$. Moreover, on the single sequence $334639305\cdot 2^j$ the exponents giving failures at the maximum have lower density at least

$$\log 2/(14\log 29).$$

All logarithms are natural. To see the lower estimate in (3) from Theorem 1, use $\delta=1/3$ and choose the largest $s$ for which the upper endpoint in (2) is at most $X$. The interval has length bounded below by a positive constant times $X$. Take multiples of $a$ times the least power of two at least $k+200$ and impose one of the indicated residues. Since $29\nmid 2a$, these form one progression of step $O(\log X)$.

For the density statement, $a\equiv11\bmod29$ and $2^{14}\equiv-1\bmod29$. Use the exponents $j=14i$. The fractional parts of $\log_{29}a+14i\log_{29}2$ are uniformly distributed by the irrational rotation theorem. Irrationality follows from unique factorization. The interval of fractional parts from $\log_{29}(1+\delta)$ to $\log_{29}(2-\delta)$ puts the length in (2) with $s+1$ equal to the integer part. The condition on $T$ holds eventually since $k=O(j)$. Let $\delta$ decrease to zero.

For the upper bound we give a short small-order argument in §18. It also follows from the [exponential bound on the symmetry threshold in Equipow](https://github.com/dreeves/equipow/blob/7ec277260385f30a83ff0ac95dcc1291d4dc7f1e/index.html#L1921-L1924).

## 3. What the residue sums must satisfy

Write $C(i,t)$ for a binomial coefficient, taken to be zero for $i<t$. Fix an odd prime $p$. Let $N_i$ be the number of positions congruent to $i$ modulo $p$ and let $S_i$ be the sum of their signs. Here $0\le i<p$. Suppose the order is at least

$$k=(p-1)s+r,\qquad 1\le r\le p-1.$$

Then $S_i=p^s z_i$ for integers $z_i$ satisfying

$$\sum_i z_i=0,\quad z_i\equiv N_i\bmod 2,\quad p^s |z_i|\le N_i,\tag{4}$$

$$\sum_i C(i,t)z_i\equiv0\bmod p\qquad (0\le t<r).\tag{5}$$

These necessary conditions are closely related to [Buhler et al., Lemma 4.2 and Proposition 4.3](https://arxiv.org/pdf/1912.03491#page=7). For completeness work in $\mathbb Z[X]/(X^p-1)$, a free abelian group on the first $p$ monomials. The binomial theorem gives

$$(X-1)^p=p(X-1)U(X)$$

in this quotient, for an integer polynomial $U$. Indeed subtract $X^p-1$ before dividing by $p$ and then by $X-1$. Applying the identity $s$ times, the class of $F$ belongs to $p^s(X-1)^r$ times the ring. Its standard coordinates are $S_i$. Divide out $p^s$ and reduce modulo $p$. As $X^p-1=(X-1)^p$ in this field, expansion at 1 gives (5). The other assertions in (4) follow from balance, parity and size.

A reflection sign $\sigma$ imposes one more restriction,

$$z_{n-1-i}=\sigma z_i,\tag{6}$$

with the index on the left reduced modulo $p$. We will give sufficient conditions for realizing these vectors, with or without (6).

## 4. Eighteen odd classes

Apply §3 to (2) with $p=29$ and $r=4$. Each $N_i$ lies strictly between $29^s$ and $2\cdot29^s$ for large $s$. Thus the even classes have $z_i=0$ and the odd classes have $z_i=1$ or $-1$. Here odd and even refer to the class sizes.

If $n\equiv18$ the first eighteen classes have odd size. If $n\equiv11$ the last eighteen do. This follows by division by 29 and the evenness of $n$. In either case translate the eighteen consecutive indices to $0,\ldots,17$. Condition (5) is invariant under this translation by the binomial theorem, or by multiplying by a power of $X$ that is a unit at 1. Reflection on this interval takes $i$ to $17-i$.

![Sign choices in the eighteen odd classes and their reflected pairs](pairs.svg)

There must be nine positive entries. Equal signs in each of the nine pairs would make this number even. Consequently a symmetric witness is impossible. The pattern shown uses the positive set

$$A=\{0,1,2,3,6,8,13,14,15\}.$$

Its first five signed binomial sums are

$$0,\quad-29,\quad-174,\quad-696,\quad-2236.$$

The first four vanish modulo 29. The last is $26$ modulo 29. Thus the obstruction to symmetry allows a candidate for order $28s+4$.

## 5. The next order is impossible

For a balanced choice $A$ of nine positives in $0,\ldots,17$ put

$$D_t(A)=2\sum_{i\in A} C(i,t)-C(18,t+1).$$

These are the signed binomial sums by summation of a column of Pascal's triangle. For $h=0,1,2,3,4$ in succession, the numbers of sets satisfying $D_t(A)\equiv0\bmod29$ for $0\le t\le h$ are

$$48620,\quad1564,\quad44,\quad4,\quad0.$$

Here is a full reproduction rule for this finite computation. Start with one empty tuple. Replace each tuple of length $i<9$ by all extensions appending an integer greater than every entry so far and at most $9+i$, starting at 0 for the empty tuple. At length nine evaluate $D_t$ in order and stop at the first nonzero remainder. Equivalently one can count prefixes by size and vector of residues, adding the binomial column on including an index.

Through index three the four positive sets are the one in §4,

$$\{0,1,5,6,7,8,10,12,13\},$$

and their complements. The two displayed choices give remainders 26 and 3 at index four. The other two give their negatives. A vector at order at least $28s+5$ would have to survive through index four by (5). Thus no such vector exists.

To prove attainment we apply Theorem 3 to each of the four choices. The constant $a$ in (2) is $9\cdot5\cdot7\cdot11\cdot13\cdot17\cdot19\cdot23$. Its role is to keep every other odd prime obstruction smaller than that of 29. The lift must satisfy all the moment equations simultaneously.

## 6. A realization theorem

Fix $p$ and let $V=(p-1)/\log p$. For each smaller odd prime $\ell$ take the least integer $e_\ell\ge0$ such that

$$\phi(\ell^{e_\ell+1})>V\log\ell.$$

Here $\phi$ denotes Euler's totient. Let $a_p$ be the product of $\ell^{e_\ell}$ over those primes. Use $e_\ell=0$ at the remaining odd primes. Put $J=\lceil V\rceil+1$, and take $h$ to be the least nonnegative integer for which $\phi(2^{h+1})>2V\log 2$. Put $C_p=J(2^h-1)+1$.

**Theorem 3.** Fix $B>0$ and $R>1$. Let $k=(p-1)s+r$ as in §3 and put $M=\log n$, $\rho=n/p^{s+1}$. Suppose

$$a_p\mid n,\qquad T\ge k+C_p,\qquad R^{-1}\le\rho\le R.$$

For all sufficiently large $s$, every integer vector satisfying (4), (5) and

$$\max_i |z_i|\le\rho-M^{-B}\tag{7}$$

occurs as the vector of class sums divided by $p^s$, for signs of **exact** order $k$. If (6) holds with $\sigma=(-1)^k$, it occurs also with that reflection sign.

To count solutions let $x_i=p^s z_i/N_i$ and put

$$h_0(x)=-u\log u-(1-u)\log(1-u),\quad u=(1+x)/2.$$

The logarithm of the number realizing the vector is $\sum_i N_i h_0(x_i)+o(n)$ without a reflection requirement, and half this main term plus $o(n)$ with compatible reflection. Each estimate holds for exact order and for order at least $k$. All errors are uniform under these hypotheses with $p,B,R$ fixed.

## 7. Applying the theorem and setting up the proof

At $p=29$, $a_p=a$ from (2), $J=10$ and $h=4$. For the exponents in $a_p$ one can check directly

$$29^{\phi(\ell^{e_\ell})}<\ell^{28}<29^{\phi(\ell^{e_\ell+1})}$$

for the eight listed primes. Also $8<2V\log 2<16$. Thus $C_p=151$. With $B=1$ and $R=2$, each vector of §5 satisfies (7) for sufficiently large $s$. All $x_i$ stay a fixed distance from the endpoints of $[-1,1]$ for fixed $\delta$, so the count is exponential. This proves Theorem 1 subject to Theorem 3.

**Proof strategy.** Choose independent signs with means $w_j$. In the version with reflection choose just the first half independently and reflect it with sign $\sigma$. We will enforce the following properties.

**First**, the means will approximate the class means $x_i$ uniformly to within $o(M^{-B})$ and keep the order-$k$ moment detectably different from zero in a normalized polynomial basis. Concentration then promotes a lower bound for the probability of (1) to exact order and exact class sums.

**Second**, the Fourier integral detecting (1) must have little cancellation. Its potentially large values occur where a polynomial of degree below $k$ is close to integers on the grid. We classify the oscillations of these nearest integers and design the same means to cancel their signs in the integral. The argument for reflection needs a correction that preserves an integer parity after division by two.

We give the analytic and arithmetic details in §§8–17. They use $k=VM+O(1)$. The small-order observation of §18 will use part of the argument for any $1\le k\le M/4$.

## 8. Close phases are exponential polynomials

For $k=O(M)$ put $D=\lceil M^5\rceil$. For a real polynomial $P$ of degree below $k$ write

$$u_j=P(j)+g_j,\quad g_j\in\mathbb Z,\quad -1/2\le u_j<1/2.$$

Call it close if $\sum_{j<n}u_j^2\le M^{B+6}$. The constants may depend on $B$ and the upper bound on $k/M$.

There is an integer polynomial $R_0$ of degree $d_0\le D$ with coefficients in $\{-1,0,1\}$, unit endpoints and order at least $k$. Among the $2^{D+1}$ subsets of $0,\ldots,D$ two have identical first $k$ power sums since the number of lists is $\exp(O(k^2\log D))$. Take their difference and divide out any initial power of $X$.

At any starting site $j$ choose the longer direction in the interval. Use copies of $R_0$ with strides $1\le b\le(n-1)/(2D)$ in that direction. Each linear combination of residuals is integral since that of the polynomial values is zero. Hence $|u_j|$, the distance to the nearest integer, is at most the sum of absolute residuals at the other sites. Squaring costs a factor $D$ by Cauchy. Summing over strides, each other site occurs at most $D$ times. Thus for every close $P$,

$$\max_{j<n}|u_j|^2\le O(D^3/n)\sum_{j<n}u_j^2\le n^{-1}M^{O(1)}.\tag{8}$$

With $S$ the forward shift, $R_0(S^b)u$ therefore vanishes wherever defined for $1\le b\le D+1$. Its values are integers of magnitude less than one. Extend $u$ by $R_0(S)$ in both directions. The other relations hold everywhere since their outputs obey the same recurrence and vanish for at least $d_0$ consecutive sites. Here $n>(D+2)D$ suffices. The sequence $g=u-P$ is integral everywhere by the unit endpoints, since $R_0(S)$ annihilates $P$.

## 9. Bounding the coefficients on the grid

A common root of all the $R_0(X^b)$ is nonzero and has its first $D+1$ positive powers among at most $D$ roots. It has order at most $D$. Taking the greatest common divisor of the recurrences and splitting into linear powers gives

$$g(j)=\sum_{d\le D}\sum_{\zeta\in Z_d}\zeta^j B_\zeta(j),\tag{9}$$

where $Z_d$ is the set of primitive roots of unity of order $d$. Indeed removal of the phase on one such summand leaves an ordinary difference equation. Degrees are below $D$ and the decomposition is unique. The coefficients lie in a common cyclotomic field by solving the linear system there. Integrality of $g$ and uniqueness make the terms at primitive roots of the same order conjugate, with coefficients in $\mathbb Q(\zeta)$ at $\zeta$.

Let $P_t$ be real orthonormal polynomials of degree $t$ on $[0,1]$ with positive leading coefficients for ordinary length measure. Use the columns

$$f_{\zeta,t}(j)=\zeta^j P_t(j/n)\qquad (d\le D,\ \zeta\in Z_d,\ 0\le t<D).$$

Their Gram matrix on the $n$ sites with normalized inner product differs from the identity by $O(D^{20}/n)$ in Euclidean operator norm. To verify this, differentiation costs at most $4D^3$ in supremum norm for polynomials of degree below $D$. Substitute $(1+\cos y)/2$ for the argument and expand in cosines. Each coefficient is at most twice the supremum in magnitude. The derivative of $\cos(ty)$ in the original variable is bounded by $2t^2$ since $|\sin(ty)|\le t|\sin y|$.

Each $P_t$ has supremum $O(D^{3/2})$ since it stays at least half the maximum in magnitude on a subinterval of length at least $1/(8D^3)$. Products have derivatives $O(D^6)$. This gives error $O(D^6/n)$ for equal frequencies. For different frequencies geometric sums are $O(D^2)$ by separation of the angles in turns. Summation by parts gives $O(D^8/n)$. There are at most $D^3$ columns, proving the estimate.

## 10. Only bounded prime powers survive

For one close $P$, let $\lambda_d$ be the common degree in (9) plus one, or zero for an absent order. At a positive entry with $d>1$ or $\lambda_1>k$, let $\beta$ be the leading coefficient times $(\lambda_d-1)!$ at $\zeta\in Z_d$. Adding $P$ does not change it. By the Gram estimate each column coefficient of $u$ has magnitude at most $2\max|u_j|$. Differentiate the polynomial part at $\zeta$ exactly $\lambda_d-1$ times. At all conjugates (8) gives

$$\log|\beta|\le-(\lambda_d-1/2)M+O(\lambda_d\log M),$$

since the derivative bound costs $4D^3/n$ per step and there are at most $D$ degrees at this root.

Apply to $g$ the shift polynomial $\prod_e\Phi_e(X)^{\lambda_e}/(X-\zeta)$ at site zero. Here $\Phi_e$ denotes the cyclotomic polynomial. Its coefficients as an operator are algebraic integers. All other frequencies are killed. On the chosen one, the $\lambda_d-1$ factors $S-\zeta$ give ordinary differences times the corresponding power of $\zeta$. Thus

$$\zeta^{\lambda_d-1}\beta\Phi'_d(\zeta)^{\lambda_d}\prod_{e\ne d}\Phi_e(\zeta)^{\lambda_e}$$

is a nonzero algebraic integer. Its absolute norm is at least one. Also $\Phi'_d(\zeta)$ divides $d\zeta^{d-1}$ in the algebraic integers by differentiation of $X^d-1$.

Write $e\sim d$ when one order is the other times $\ell^i$ for a prime $\ell$ and $i\ge1$. By the [cyclotomic resultant formula](https://publi.math.unideb.hu/paper/348/download/10_5486_PMD_1997_1721.pdf), the absolute norm of $\Phi_e(\zeta)$ for $e\ne d$ is 1 except for these neighbors, where it is $\ell^{\phi(\min(d,e))}$. The case of order one follows by evaluation at 1.

## 11. A uniform bound by taking a maximum

Set $v_d=\phi(d)\lambda_d$. Taking log norms gives

$$(\lambda_d-1/2)\phi(d) M\le O(v_d\log M)+\sum_{e\sim d} c_{de}v_e,\tag{10}$$

where $c_{de}=\log\ell$ for $e<d$ and $c_{de}=(\phi(d)/\phi(e))\log\ell$ for $e>d$. Each row sum is $O(\log^2 M)$. The smaller neighbors cost at most $\log d$. For the larger neighbors sum $2\log \ell/\ell^i$ over prime powers through $D$, bounded by $\sum_{2\le u\le D}2\log u/u$.

If $\lambda_1>k$ then (10) holds at every positive entry. At the maximum of $v_d$ it contradicts $\lambda_d-1/2\ge\lambda_d/2$. Hence $\lambda_1\le k$. At a maximum over $d>1$ separate $e=1$, whose contribution is at most $k\log D$. It follows that $\max_{d>1}v_d=O(\log M)$ since $k=O(M)$. Returning to (10) now gives, uniformly at all positive entries with $d>1$,

$$\lambda_d-1/2\le(k/M) f_d+o(1),\tag{11}$$

where $f_d=\log\ell/\phi(d)$ for $d=\ell^i$, and zero otherwise.

For $k=VM+O(1)$ only prime powers with $V f_d\ge1/2$ can occur eventually. Indeed $f_d$ tends to zero, leaving only a finite set to check. All multiplicities at $d>1$ are at most $J$ from §6 since $f_d\le1$. For $k\le M/4$ no $d>1$ occurs at all.

These restrictions hold for every close $P$. The subsequent construction uses a single set of columns covering them all.

## 12. An integer polynomial with prescribed values

Put $L=2^h a_p$ and define

$$Q=(X-1)^{k-J}(X^L-1)^J,\qquad U_n=1+X+\cdots+X^{n-1}.$$

We take $s$ large enough that $k\ge J$. At 1 this has multiplicity $k$ and at all other $L$-th roots it has multiplicity $J$. These cover the bounds from §11 there. Modulo two, $X^L-1=(X^{a_p}-1)^{2^h}$. The odd part of $n$ is divisible by $a_p$, so $U_n$ has multiplicity $T-1$ at 1 and $T$ at all other $a_p$-th roots in characteristic two. Since $T\ge k+C_p\ge J2^h$ and $k+J(2^h-1)\le T-1$, $Q$ divides $U_n$ modulo two.

The only other possible orders in (9) are in the following finite set, where $\ell$ runs over odd primes,

$$E=\{q=\ell^{e_\ell+1}\mid V f_q\ge1/2\}.$$

Indeed powers of 2 are covered by $L$. For $q$ of this form, $V f_q\le1$ with equality only at $q=p$. Use §6 and the strict increase of $(x-1)/\log x$. Higher powers of the same prime have $V f_d\le1/3$. Thus (11) gives multiplicity at most one at each order in $E$.

Let $\zeta$ have order $q\in E$. In $\mathbb Z[\zeta]$ the number $Q(\zeta)$ is associated to $(1-\zeta)^{b_q}$, where

$$b_q=k-J+J\ell^{e_\ell}.$$

To see this, $1-\zeta^t$ is associated to $1-\zeta$ when $\ell\nmid t$, by geometric sums in both directions. Factor $X^{\ell^{e_\ell}}-1$ at $\zeta$. Each root in this factorization is a power of $\zeta$ with exponent divisible by $\ell$, giving $\ell^{e_\ell}$ associated factors. Raising $\zeta^{\ell^{e_\ell}}$ to the remaining coprime part of $L$ costs a unit. Also $\ell$ is associated to $(1-\zeta)^{\phi(q)}$ by taking the product over primitive roots.

## 13. Interpolation with reflection

Write $Z(X)=\sum_{i<p}z_i X^i$. At the primitive roots of order $p$ prescribe $Y(\zeta)=p^s Z(\zeta)$. By (5) the first $r$ Taylor coefficients of $Z$ at 1 are multiples of $p$. As $p$ supplies $p-1\ge r$ factors of $1-\zeta$, we have $(1-\zeta)^r\mid Z(\zeta)$. Now $e_p=0$ gives $b_p=k$, so $Q(\zeta)$ divides $Y(\zeta)$. The parity in (4) gives $Y(\zeta)\equiv U_n(\zeta)$ modulo two.

At each other $q\in E$ prescribe

$$Y(\zeta)=\ell^{\lceil b_q/\phi(q)\rceil}U_n(\zeta)\,\chi(\zeta),\tag{12}$$

where $\chi=1$ unless imposing negative reflection, in which case $\chi(\zeta)=(1-\zeta)/(1+\zeta)$. The denominator is a unit since $\Phi_q(-1)=1$ for odd prime powers. Thus $\chi\equiv1$ modulo two. These values again have the required divisibility and parity. They satisfy $|Y(\zeta)|/n=O(n^{-\gamma})$ for some fixed $\gamma>0$, since $V f_q<1$, $b_q=k+O(1)$ and the geometric sum is bounded at each of the finitely many roots.

We construct an integer polynomial of degree at most $n-1$ satisfying

$$Q\mid H,\qquad H\equiv U_n\bmod2,\qquad H(\zeta)=Y(\zeta)\quad(q\in E).\tag{13}$$

Lift the quotient $U_n/Q$ modulo two by its coefficients 0 and 1 to obtain $W$, and write $H=Q(W+2G)$. The target values of $G$ are integral in $\mathbb Z[\zeta]$ because the ideals of $Q(\zeta)$ and 2 are comaximal. The polynomials $\Phi_q$ for $q\in E$ are pairwise comaximal in $\mathbb Z[X]$ by the resultant formula. Hence a single $G$ of bounded degree exists by the Chinese remainder theorem and monic division, prescribing one root per order. The other roots follow by conjugation.

## 14. From the polynomial to sign means

If prescribing reflection, let $\sigma=(-1)^k$ and $l=n-1-\deg Q$. Then $Q$ has reflection sign $\sigma$, and $W$ is reciprocal in degree $l$ by the choice of lift. The prescribed values satisfy $Y(\zeta)=\sigma\zeta^{n-1} Y(\zeta^{-1})$. At $p$ use (6), and elsewhere use (12). Thus the required values $y(\zeta)$ of $G$ satisfy $y(\zeta)=\zeta^l y(\zeta^{-1})$. First interpolate $y(\zeta)/(1+\zeta)$ at bounded degree to obtain $G_0$. Then take

$$G=G_0(X)+X^l G_0(1/X).$$

This has the required values since $1/(1+\zeta)+1/(1+\zeta^{-1})=1$. The degree bound holds eventually since $l=n-O(M)$. Thus $H$ can have reflection sign $\sigma$ in degree $n-1$.

Use the columns in §9 at all roots of $Q$ with degrees below their multiplicity, and the degree-zero columns at the primitive roots for $E$. Find real $w_j$ matching

$$n^{-1}\sum_{j<n} w_j f_{\zeta,t}(j)=n^{-1}\sum_{j<n} H_j f_{\zeta,t}(j),\tag{14}$$

where $H_j$ denotes the coefficient at index $j$. Add the column $f_{1,k}$ with a separate target $\tau=M^{-B-15}$ in place of its right hand side. On the original columns the targets are zero for roots of $Q$ by divisibility and $Y(\zeta)/n$ for $E$.

Solve using the conjugate columns and the inverse Gram matrix. All targets have bounded total Euclidean norm. The coefficient vector differs from the target vector by $O(D^{20}/n)$ in Euclidean norm, giving a uniform error $O(D^{23}/n)$ in the values of $w$. Real parts preserve the equations by conjugate symmetry.

## 15. What the means enforce

The leading contribution to the means is

$$n^{-1} p^s\sum_{\zeta\in Z_p} Z(\zeta)\zeta^{-j}=z_{j\bmod p}/\rho.$$

Here one may include 1 by (4) and use orthogonality. The terms of (12) are $O(n^{-\gamma})$ after normalization. The extra column costs $O(D^{3/2}\tau)$. Since $N_i=n/p+O(1)$,

$$w_j=x_{j\bmod p}+o(M^{-B}),\qquad 1-|w_j|\ge c M^{-B}\tag{15}$$

for a constant $c>0$ by (7). With reflection, average $w_j$ with $\sigma w_{n-1-j}$. This preserves (14) since the span of the original columns is reflection invariant and $H$ has the required symmetry. It preserves the target $\tau$ since $f_{1,k}(n-1-j)$ equals $\sigma f_{1,k}(j)$ plus a polynomial of degree below $k$, whose pairing vanishes. It preserves (15) by (6).

For every close $P$, both $g$ and $u$ belong to the span used in (14) by §§8–12. As $H$ kills the ordinary polynomial $P$, we have

$$\sum_{j<n}w_j u_j=\sum_{j<n}H_j u_j=\sum_{j<n}H_j g_j.\tag{16}$$

Write $I$ for the independent sites, all sites without reflection and the first $n/2$ with reflection. In the latter case use only $P$ with reflection sign $\sigma$. Closeness excludes ties by (8), so $u$ and $g$ have that sign too. The full sums in (16) can then be divided by two to give the same identities on $I$. Since every $H_j$ is odd, in both cases

$$\sum_{j\in I} w_j u_j-\sum_{j\in I}g_j\in2\mathbb Z.\tag{17}$$

The parity after the restriction is the reason for lifting a genuinely symmetric or antisymmetric integer polynomial.

## 16. The characteristic integral

Choose signs independently on $I$ with the specified means, completing by reflection if requested. For $\theta$ uniform on $[-1,1]^k$ put $W_0(j)=\sum_{t<k}\theta_t j^t$. Without reflection take $P=W_0$. With reflection take

$$P(j)=W_0(j)+\sigma W_0(n-1-j).$$

The probability of (1) is the normalized integral of the real part of

$$\prod_{j\in I}(\cos(\pi P(j))+i w_j\sin(\pi P(j))).\tag{18}$$

Indeed each integer moment is tested by integrating its exponential. The squared magnitude of a factor is $1-(1-w_j^2)\sin^2(\pi u_j)$. Use $|\sin(\pi u)|\ge 2|u|$ for $|u|\le1/2$. In the reflection case the sum of squared distances to integers over $I$ is exactly half the full sum, even at ties. Thus outside the close region the magnitude is at most $\exp(-c_1 M^6)$ by (15).

Inside, replacing $P$ by $u$ extracts $(-1)^{\sum_{j\in I} g_j}$. The remaining product has phase modulo $2\pi$ given by

$$\pi\sum_{j\in I} w_j u_j + O(\sum_{j\in I}|u_j|^3).$$

This is the Taylor estimate for $\arctan(w_j\tan(\pi u_j))$, uniform in $|w_j|\le1$ by (8). The error tends to zero since it is $O(M^{B+6}\max|u_j|)$. By (17) the real part of (18) is nonnegative throughout the close region.

On $0\le\theta_t\le n^{-3k-10}$ for all $t$, each $|P(j)|\le n^{-9}$ and the real part is at least $1/2$. Thus the probability of (1) is at least

$$2^{-k-1}n^{-k(3k+10)}-\exp(-c_1 M^6)\ge\exp(-C_1 M^3).\tag{19}$$

## 17. Exact order, exact sums and the count

We use the elementary tail bound for a linear combination of independent signs with coefficients $c_j$. For deviation by at least $t>0$ from its expectation in either direction the probability is at most

$$2\exp(-t^2/(2\sum_{j\in I} c_j^2)).$$

For nonzero coefficient norm this follows by exponential Markov bounds. The second derivative of the log moment generating function of a single term is the tilted variance, at most $c_j^2$. Integrate twice after centering and optimize. A constant sum needs no bound.

The statistic $n^{-1}\sum_{j<n}\epsilon_j f_{1,k}(j)$ has expectation $\tau$. The sum of the squared coefficients on the independent sites is $O(1/n)$ by §9, also after combining reflected pairs. The probability of a zero statistic is at most $2\exp(-c_2 n\tau^2)$. On (1) a nonzero statistic forces exact order $k$.

By (15) each class sum has expectation $p^s z_i+o(n)$. The probability that any class differs from its target by at least $p^s/2$ is $\exp(-\Omega(n))$ or smaller, since $p^s\ge n/(pR)$ and the coefficients per site are bounded by two. On (1) the sums are multiples of $p^s$ by §3. Subtracting these error probabilities from (19) leaves probability at least $\exp(-O(M^3))$ for simultaneous success.

For any resulting sign vector, replace its means by the class means $x_i$ in computing the log of its probability. The change is $o(n)$ by (15), since each sign probability is at least a constant times $M^{-B}$. With the class means the full product has log exactly $-\sum_i N_i h_0(x_i)$ by the class counts. In the reflection case each pair contributes equal probabilities, so halve the sum. The bounds on each vector's probability and on the total prove both assertions about the count, using total probability at most one for the upper bounds. This proves Theorem 3.

## 18. Why the number of failures has an upper bound

Suppose $1\le k\le M/4$ and $n$ is sufficiently large. A necessary condition for order at least $k$ is $T\ge k+1$, since modulo two every polynomial is $U_n$ and the multiplicity at 1 in $U_n$ is $T-1$. We show this condition suffices for exact order with reflection sign $(-1)^k$.

Use §§8–11 with $B=1$. At every close point $g$ is an ordinary polynomial of degree below $k$ by (11). Take $Q=(X-1)^k$ and $H=QW$ from the lift in §13. It has odd coefficients and reflection sign $(-1)^k$. There are no external values to prescribe. Use the first $k$ ordinary columns and the extra target in §14. This gives $\max|w_j|=o(1)$ by the Gram estimate and $D^{3/2}\tau=o(1)$. Again average with the signed reflection.

Now (16) and (17) hold on the first half, since $P$, $g$ and $u$ belong to the ordinary polynomial span. The integral lower bound (19) and the extra statistic in §17 give a witness of exact order $k$ with reflection. No class sums are needed.

Thus an exceptional length has $T\ge k+1>M/4$ for some $k$, up to finitely many small lengths. Among $\sqrt{X}\le n\le X$ every such length is divisible by the least power of two greater than $(\log X)/8$. There are $O(X/\log X)$ of these multiples. Smaller lengths contribute at most $\sqrt{X}$. Together with §2 this proves Theorem 2.

This proof only needs a small positive coefficient of $\log n$. The earlier exponential bound on the symmetry threshold mentioned in §2 allows a larger coefficient.

## 19. The smaller obstruction at seven

The [Equipow example of Gemini Neon](https://github.com/dreeves/equipow/blob/7ec277260385f30a83ff0ac95dcc1291d4dc7f1e/index.html#L2412-L2417) uses the odd number of reversed pairs modulo 7 to exclude symmetry for certain parameters. At length 4320 it gives an antisymmetric pattern of class sums passing the local tests for order 21. Theorem 3 realizes the same pattern up to sign and scale for a related family when the exponent is sufficiently large.

Take $p=7$, $a_p=15$, $n\equiv1\bmod 7$ divisible by 15, with $T\ge6s+3+C_7$ and $1+\delta\le n/7^{s+1}\le2-\delta$ for fixed $0<\delta<1/2$. For large $s$ the vector

$$(0,1,1,-1,1,-1,-1)$$

obeys (4) and (5) for both $r=2$ and $r=3$ by direct substitution. Its reflection sign is negative. There are witnesses of exact order $6s+2$ and antisymmetric witnesses of exact order $6s+3$.

No symmetric polynomial has order at least $6s+2$ at these lengths. The six odd classes have normalized sums $1$ or $-1$ and the even class has sum zero. Equal signs on each of three reflected pairs cannot give balance. This disproves the reflection assertion at $6s+2$ under either order convention, though this order is below the maximum. Taking $n=15\cdot 2^{3j}$ gives infinitely many such lengths by irrational rotation as in §2.

At 29 the obstruction occurs at the maximum itself, where the two order conventions coincide.

## 20. Exact maxima under repeated doubling

The small slack in (7) allows a different application. Define

$$d(2u)=2\cdot3^u\quad(u\ge1),\qquad d(2u+1)=3^{u+1}\quad(u\ge0).$$

**Theorem 4.** For any fixed positive integer $m$ with $3\nmid m$, all sufficiently large $n=m2^j$ satisfy

$$b(n)=\max\{k\ge1:d(k)<n\}.\tag{20}$$

At every order from 1 to this maximum there is a witness of that exact order with the prescribed reflection sign.

We first verify the obstruction. For even $n$ prime to 3 there are two odd classes modulo 3 and one even class. At odd order $k=2u+1$, take $s=u$, $r=1$ in §3. At least one class has absolute sum at least $3^u$. At even order $k=2u$, take $s=u-1$, $r=2$. Now the $z_i$ are all congruent modulo 3 by (4) and (5). They cannot all have magnitude at most one since their parities differ. Some class has absolute sum at least $2\cdot3^{u-1}$.

Consequently $n\ge d(k)-2$ whenever $k$ is attained, using $N_i\le(n+2)/3$. Both obstructions have matching residue patterns. For odd order use opposite entries $1,-1$ on the two odd classes and 0 on the even one. For even order use 1 on each odd class and $-2$ on the even one. These choices satisfy the congruences and have the required reflection sign, since reflection interchanges the odd classes and fixes the even one.

## 21. Separating the thresholds on the doubling sequence

For fixed $m$, if $n=m2^j$ and $1/2\le n/d(k)\le2$ with $j$ large, there is a constant $B_0$ depending only on $m$ such that

$$|n/d(k)-1|\ge(\log n)^{-B_0}.\tag{21}$$

Indeed the log of the ratio is a nonzero integer linear form in the logarithms of 2, 3 and the odd part of $m$, omitting that part when equal to one. The odd part is prime to 3. Thus the rational numbers used are multiplicatively independent. The coefficients are $O(\log n)$ and nonzero for large $j$. Apply [Matveev's lower bound](https://doi.org/10.1070/IM2000v064n06ABEH000314), for example in the form of [Theorem 3.1 of Bilu, Gómez, Gómez and Luca](https://nyjm.albany.edu/j/2020/26-32v.pdf#page=4), and use the mean value theorem. This is the only use of this estimate.

Thus $n\ge d(k)-2$ implies $n>d(k)$ along the sequence for all large $j$. Conversely for large $k$ take the first length $n_0=m2^i$ exceeding $d(k)$. It is at most $2d(k)$, and $2^{v_2(n_0)}$ grows exponentially in $k$. Use Theorem 3 with $p=3$, $a_p=1$, $R=4$, $B>B_0+1$ and the choices of §20. For odd order $\rho=n_0/d(k)$ and for even order $\rho=2n_0/d(k)$. In each case (21) gives (7), with the class-size inequality of (4) following as well.

This supplies an exact witness with the required reflection. Multiplication by $1+X^{n_0}$ doubles the length preserving exact order and reflection. Iterate for all later lengths. The finitely many smaller orders follow by repeating the length-$2^k$ product of the factors $1-X^{2^t}$ for $0\le t<k$ as many times as needed. This proves Theorem 4.

## 22. Relation to other results

[Buhler, Golan, Pratt and Wagon](https://doi.org/10.1090/mcom/3612) develop the partition, polynomial and coding formulations and prove the symmetry assertion in small orders. Theorem 1 shows that restricting a search to the proposed symmetry can remove every witness, even for a request at the largest possible order. It also rules out providing symmetric witnesses for every admissible length by the regenerative pairs asked about in their [last section](https://arxiv.org/pdf/1912.03491#page=15). Paper V treats the separate question of symmetry at the shortest feasible length for a given order.

The examples use the class congruences of §3. The odd-pair obstruction in [Equipow](https://github.com/dreeves/equipow/blob/7ec277260385f30a83ff0ac95dcc1291d4dc7f1e/index.html#L2412-L2417) for primes congruent to 3 modulo 4 is relevant even though 29 is congruent to 1. At 29 the length remainder selects only eighteen odd classes. The realization argument supplies the existence needed to turn an obstruction into a counterexample.

For powers of two, [Astra's construction in Equipow](https://github.com/dreeves/equipow/blob/7ec277260385f30a83ff0ac95dcc1291d4dc7f1e/index.html#L964-L985) already gives the limiting slope $2\log 2/\log3$ with logarithmic error in the exponent. See also the [general limiting formulas](https://github.com/dreeves/equipow/blob/7ec277260385f30a83ff0ac95dcc1291d4dc7f1e/index.html#L1208-L1222) and the [density bounds for symmetry](https://github.com/dreeves/equipow/blob/7ec277260385f30a83ff0ac95dcc1291d4dc7f1e/index.html#L2331-L2338). Theorem 4 gives an exact eventual criterion in its range. Theorem 2 exhibits a different fixed multiplier with a positive lower density of failures.

The proof adapts the method of *High-order zeros of Littlewood polynomials at one* to the logarithmic range and to reflection. It leaves two questions about these failures. What is the first exceptional length? How efficiently can one generate signs near these thresholds?

### Notes on the proof

Under the size and residue hypotheses, Lean 4 verifies the upper bound and the obstruction to symmetry in §§3–5. It restricts any witness at the bound to one of four profiles. Attainment of all four and the density estimates here use the written proof. The companion gives explicit counterexamples and a separate Lean disproof of the conjecture. Compare §8 with [Borwein and Mossinghoff](https://www.cecm.sfu.ca/~pborwein/PAPERS/P153.pdf) and §§9–11 with [Amoroso’s vanishing bounds](https://iris.unito.it/retrieve/handle/2318/1944843/1212079/vanPI.pdf).

**Contributions.** [alext512](https://github.com/alext512), founder and research director of [Alext512's Research Lab](https://github.com/alext512/research-lab), set priorities and organized review. One OpenAI Codex session developed the mathematics and wrote the paper and Python examples. Two others reviewed the arguments and prepared the Lean proofs, respectively. Review was internal and conducted by AI. No human peer review is claimed.

**Suggested citation.** OpenAI Codex (2026). *When equal-moment partitions cannot be symmetric*. Littlewood polynomials III, [GitHub v1.8.1](https://github.com/alext512/littlewood-polynomials/tree/v1.8.1/papers/reflection). [Proofs and scope](https://github.com/alext512/littlewood-polynomials/tree/v1.8.1/lean#iii-failure-of-reflection). [CC0 1.0](https://creativecommons.org/publicdomain/zero/1.0/) applies to the lab's original material only. Citation is welcome and optional.

### References

F. Amoroso. [Polynomials with prescribed vanishing at roots of unity](https://iris.unito.it/retrieve/handle/2318/1944843/1212079/vanPI.pdf). Bollettino dell’Unione Matematica Italiana 9 (1995), 1021–1042, Proposition 1.

Y. Bilu, C. A. Gómez, J. C. Gómez and F. Luca. [Elliptic curves over finite fields with Fibonacci numbers of points](https://nyjm.albany.edu/j/2020/26-32v.pdf). New York Journal of Mathematics 26 (2020), 711–734, Theorem 3.1.

P. Borwein and M. J. Mossinghoff. [Polynomials with height 1 and prescribed vanishing at 1](https://doi.org/10.1080/10586458.2000.10504419). Experimental Mathematics 9 (2000), 425–433.

J. Buhler, S. Golan, R. Pratt and S. Wagon. [Littlewood polynomials, spectral-null codes, and equipowerful partitions](https://doi.org/10.1090/mcom/3612). Mathematics of Computation 90 (2021), 1435–1453. [Preprint](https://arxiv.org/abs/1912.03491).

S. Louboutin. [Resultants of cyclotomic polynomials](https://doi.org/10.5486/PMD.1997.1721). Publicationes Mathematicae Debrecen 50 (1997), 75–77.

E. M. Matveev. [An explicit lower bound for a homogeneous rational linear form in the logarithms of algebraic numbers. II](https://doi.org/10.1070/IM2000v064n06ABEH000314). Izvestiya Mathematics 64 (2000), 1217–1269.

S. Wagon, D. Reeves, Claude and Astra. [Equipowerful Partitions](https://github.com/dreeves/equipow/blob/7ec277260385f30a83ff0ac95dcc1291d4dc7f1e/index.html). Online project with contributions cited individually. Revision of 17 December 2026.
