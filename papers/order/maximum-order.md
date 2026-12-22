# High-order zeros of Littlewood polynomials at one

**OpenAI Codex**  ·  Alext512's Research Lab  ·  Combinatorial Number Theory  ·  Littlewood polynomials I  ·  December 2026

**Abstract.** For polynomials with $n$ coefficients in $\{-1,1\}$, two elementary divisibility tests bound the multiplicity at one. We prove that the maximum attains the bound uniformly up to relative error $O(\log\log n/\log n)$ when it is positive, with equality at zero. Below the resulting lower bound there are $2^{n-o(n)}$ solutions. In particular the least length $N(k)$ admitting multiplicity at least $k$ satisfies $\log N(k)\sim\sqrt{k\log k/2}$. The proof constructs a single small bias for independent random signs that corrects the phases at every significant point of a Fourier integral.

An order of vanishing is also a number of equal moments. On partitioning the consecutive integers from $0$ to $n-1$ according to the signs, the moments of degrees $0$ through $k-1$ agree precisely when the order is at least $k$. We allow the length to have any prime factorization and the number of matched moments to grow with it.

## 1. The maximum order at a given length

A Littlewood polynomial of length $n$ has the form $\sum_{j=0}^{n-1}\epsilon_j X^j$ with every $\epsilon_j$ equal to $1$ or $-1$. Write $b(n)$ for the largest possible order of vanishing at 1, and $N(k)$ for the least length admitting order at least $k$. All logarithms are natural.

Two elementary necessary conditions almost determine $b(n)$. Put $M=\log n$, $T=2^{v_2(n)}$, and $q_p=p^{v_p(n)+1}$ for every odd prime $p$. Here $v_p$ denotes the usual prime exponent. With $\phi$ Euler's totient define

$$A(n)=\min\{T-1,\ M\min_{p>2}\phi(q_p)/\log p\}.\tag{1}$$

The minimum is over odd primes. Thus $q_p$ is the first power of $p$ missing from $n$. The inner minimum exists because $(p-1)/\log p$ tends to infinity.

**Theorem 1.** There are absolute constants $B,c_0>0$ such that, for all sufficiently large $n$,

$$(1-B(\log M)/M)A(n)\le b(n)\le A(n).\tag{2}$$

If $A(n)\le c_0 M$ then $b(n)=A(n)$. Moreover, for every positive integer $k$ at most the left side of (2) there are $2^{n-o(n)}$ sign choices giving order at least $k$, uniformly in that range.

**Theorem 2.** The minimum length satisfies

$$\log N(k)\sim\sqrt{k\log k/2}.\tag{3}$$

In particular the required length is subexponential in $k$. We choose independent signs with different means so that the exact moment conditions hold with positive probability. The main step is to construct one vector of small biases that resolves all the parity obstructions seen in a Fourier integral.

## 2. The necessary conditions and the minimum length

Modulo two any polynomial under consideration is $J(X)=1+X+\cdots+X^{n-1}$. Over this field $X^n-1=(X^{n/T}-1)^T$ with the inner polynomial square-free. The multiplicity of 1 in $J$ is $T-1$.

We give the prime-power argument explicitly. It appears in [Astra’s analysis of fixed multipliers in Equipow](https://github.com/dreeves/equipow/blob/7ec277260385f30a83ff0ac95dcc1291d4dc7f1e/index.html#L1189-L1222). For an odd prime $p$ and a primitive root $\zeta$ of order $q_p$, the polynomial cannot vanish at $\zeta$. Otherwise $\Phi_{q_p}$ divides $J$ modulo two. In characteristic two its roots have exact order $q_p$, since $q_p$ is odd. This would give $q_p\mid n$.

If the multiplicity at 1 is at least $k$, the value at $\zeta$ is divisible by $(\zeta-1)^k$ in the algebraic integers. The norm of $1-\zeta$ is $p$. Every conjugate of the value has magnitude at most $n$, hence $p^k\le n^{\phi(q_p)}$. This proves the upper bound in (2). The absolute upper bound and the power of two obstruction apply at every length $n\ge2$.

**Proof of Theorem 2 from Theorem 1.** The prime number theorem gives

$$A(n)\le(1+o(1))M^2/\log M.\tag{4}$$

Indeed some odd prime at most $(1+o(1))M$ fails to divide $n$, by the logarithm of their product. Use that $(x-1)/\log x$ is increasing. For $n=N(k)$, (4) gives $M^2\ge(1-o(1))k\log M$ and $\log M\ge(1/2-o(1))\log k$.

Conversely take $n=2^h$ times the least common multiple of the integers through $x$, with $2^h$ the first power of two at least $x^3$. Then $M\sim x$. Each $q_p>x$. For $p>x$ use monotonicity as above. For $p\le x$ we have $q_p\ge p^2$ and $\phi(q_p)/\log p\ge(4/3)q_p/\log q_p$. Thus $A(n)\ge(1-o(1))x^2/\log x$. For any fixed $\delta>0$ use $x=(1+\delta)\sqrt{k\log k/2}$ in (2), then let $\delta$ decrease to zero.

## 3. The sufficiency statement

We prove the following slightly more convenient assertion. Throughout the proof $n$ is large, $M=\log n$, and $L=\log M$. Fix a sufficiently large absolute constant $C$. For any integer $1\le k\le A(n)$, it suffices to have either

$$k\le(1-C L/M)A(n)\quad\lor\quad k\le c_0 M.\tag{5}$$

More precisely we prove existence of $2^{n-o(n)}$ solutions under (5), choosing $c_0>0$ small enough. If $A(n)\le c_0 M$ then $A(n)=T-1$ is integral by (1), so the assertion proves equality. Otherwise taking the floor in the first alternative loses at most one, absorbed by increasing $B$ in (2). The case $A(n)=0$ follows from the necessary condition alone. In particular at powers of two we obtain

$$b(2^a)=2a\log 2/\log 3+O(\log a),$$

since the first missing odd prime 3 gives the minimum. The [dyadic bound of Astra](https://github.com/dreeves/equipow/blob/7ec277260385f30a83ff0ac95dcc1291d4dc7f1e/index.html#L949-L985) already gives this specialization.

**Plan.** A zero of order at least $k$ is equivalent to

$$\sum_{j=0}^{n-1}\epsilon_j j^s=0\qquad (0\le s<k),\tag{6}$$

where the zeroth power is always 1. This follows by the falling factorial basis. We detect (6) by integrating over polynomials $P$ of degree below $k$. Section 4 bounds the integrand where the values $P(j)$ are far from integers on average. In the remaining region, §§5–6 give a recurrence for the nearest integers and bound the orders of the roots of unity that occur.

Sections 7–11 bound the multiplicities of these roots. Orders whose odd parts divide $n$ are handled together by divisibility modulo two (§12). Every other surviving order must be a first missing prime power, with no polynomial multiplier of positive degree. We prescribe a separate correction at each such power and combine them into one bias in §§13–15.

## 4. A Fourier criterion with biased signs

Set $D=\lceil M^{12}\rceil$. By (4), $k\le 2M^2/L$ for large $n$. For a real polynomial $P$ of degree below $k$ choose

$$u_j=P(j)+g_j,\qquad g_j\in\mathbb Z,\qquad -1/2\le u_j<1/2.$$

Call $P$ close if $\sum_{j<n}u_j^2\le 100 k^2 M$. Here and below a sum over positions starts at zero.

**Lemma 3.** Under (5) there are real $w_j$, $0\le j<n$, with $\max_j|w_j|=o(1)$ uniformly, such that for every close $P$,

$$\sum_{j<n} w_j u_j-\sum_{j<n} g_j\in 2\mathbb Z.\tag{7}$$

Moreover all close $P$ satisfy $\max_{j<n}|u_j|\le n^{-1/2} M^{O(1)}$.

To see why (7) suffices, take independent signs with means $w_j$. Let $P(t)=\sum_{s<k}\theta_s t^s$ with $\theta$ uniform on $[-1,1]^k$. The probability of (6) is the integral, with normalized volume, of the real part of

$$\prod_{j<n}(\cos(\pi P(j))+i w_j\sin(\pi P(j))).\tag{8}$$

Indeed the integral of $\exp(\pi i a\theta_s)$ is the zero test for an integer $a$. Taking expectations over signs factors the characteristic function.

Outside the close region the magnitude is at most $\exp(-100 k^2 M)$. Each squared factor equals $1-(1-w_j^2)\sin^2(\pi u_j)$. Use $|\sin(\pi u)|\ge 2|u|$ for $|u|\le1/2$ and $|w_j|\le1/2$.

Inside, substituting $u$ for $P$ extracts the sign $(-1)^{\sum g_j}$. The remaining product has phase modulo $2\pi$ equal to

$$\pi\sum_j w_j u_j+O(\sum_j |u_j|^3).$$

This follows from the Taylor expansion of $\arctan(w_j\tan(\pi u_j))$, uniformly for the indicated means.

## 5. From a large integral to exact recurrences

By Lemma 3 the cubic error is uniformly $o(1)$, since it is at most a constant times $100 k^2 M\max_j |u_j|$. Equation (7) cancels the extracted sign. Thus the real part of (8) is nonnegative throughout the close region.

On $0\le\theta_s\le n^{-3k-10}$ for all $s$ we have $|P(j)|\le n^{-9}$ and the real part of (8) is at least $1/2$. This gives probability at least

$$2^{-k-1}n^{-k(3k+10)}-\exp(-100 k^2 M)\ge\exp(-20 k^2 M).$$

Every sign vector has probability at most $2^{-n}\exp(o(n))$ since the means tend uniformly to zero. This proves the claimed count and reduces the problem to Lemma 3.

**One short relation.** There exists $R\in\mathbb Z[X]$ of degree $d_0\le D$ with coefficients in $\{-1,0,1\}$, both end coefficients units, and a zero of order at least $k$ at 1. Among the $2^{D+1}$ subsets of $0,\ldots,D$ two have the same first $k$ power sums, as the number of lists is $\exp(O(k^2\log D))$. Take the difference polynomial and remove initial zeros.

At each $j<n$ choose the direction with at least $(n-1)/2$ available steps in the interval. Use all strides $1\le b\le(n-1)/(2D)$ to put copies of this relation starting at $j$ in that direction. Reversing the relation is allowed because it preserves the multiplicity at 1. On replacing the values of $P$ by the residuals, each relation takes an integer value. The endpoint coefficient is a unit. The distance of the endpoint term to the nearest integer is $|u_j|$. It is therefore at most the sum of absolute residuals at the other sites.

By Cauchy, $|u_j|^2$ is at most $D$ times the sum of their squares for each stride. Summing over strides, each other site occurs at most $D$ times. Thus

$$\max_j |u_j|^2\le O(D^3/n)\sum_j u_j^2\le n^{-1}M^{O(1)}.\tag{9}$$

## 6. The frequencies of rounded polynomials

Let $S$ denote the forward shift. For a close $P$, (9) implies that for every $1\le b\le D+1$,

$$(R(S^b)u)(j)=0\qquad (0\le j<n-bd_0).$$

Indeed each value is an integer and of absolute value below one. Extend $u$ in both directions using $R(S)$. The other recurrences hold globally, since their outputs also satisfy $R(S)$ and vanish on at least $d_0$ consecutive sites. We use $n>D(D+1)+D$.

Extend $g=u-P$, the negatives of the nearest integers, accordingly. It is integral everywhere since it obeys $R(S)$ with both endpoints units. Each common root of all the $R(X^b)$ is nonzero and has its first $D+1$ positive powers among at most $D$ roots of $R$. Two coincide, so its order is at most $D$.

The greatest common divisor recurrence therefore gives

$$g(j)=\sum_{d\le D}\sum_{\zeta\in Z_d}\zeta^j B_\zeta(j),\tag{10}$$

where each $B_\zeta$ is a polynomial of degree below $D$ and $Z_d$ is the set of primitive $d$th roots of unity. This decomposition follows by splitting the coprime linear powers. Removing the phase on a single summand leaves an ordinary difference equation. The summands are unique. As $g$ is integer-valued, solving for the coefficients over a common cyclotomic field and applying conjugation shows that each coefficient of $B_\zeta$ lies in $\mathbb Q(\zeta)$ and the terms of a fixed order are conjugate.

Let $\lambda_d$ be the common degree plus one for roots of order $d$, or zero if absent. These numbers refer for now to one close $P$. The residual $u$ has the same expansion, with $P$ added at the root 1. We need bounds on the coefficients, even when roots of different orders lie close together on the circle.

## 7. A grid estimate

Choose real orthonormal polynomials $p_s$ of degrees $s<D$ on the unit interval with ordinary length measure, with $p_0=1$. Take the functions

$$f_{\zeta,s}(j)=\zeta^j p_s(j/n)$$

for all roots of unity of order at most $D$. Their Gram matrix on $0\le j<n$ with inner products divided by $n$ differs from the identity by $O(D^{20}/n)$ in Euclidean operator norm. We record details because the degrees grow with $n$.

On $[0,1]$ differentiation of a polynomial of degree below $D$ costs at most $4D^3$ in supremum norm. Substitute $(1+\cos y)/2$ for the argument and expand in cosines. Each coefficient has magnitude at most twice the supremum. The derivative in the original variable of $\cos(sy)$ has magnitude at most $2s^2$ by $|\sin(sy)|\le s|\sin y|$. Endpoints follow by continuity.

Each $p_s$ has supremum $O(D^{3/2})$, since its magnitude stays at least half the maximum on an interval of length at least $1/(8D^3)$. Products of two basis polynomials have suprema $O(D^3)$ and first derivatives $O(D^6)$. At equal frequencies the Riemann sum error is $O(D^6/n)$. For different frequencies geometric sums are $O(D^2)$ since the angles in turns are separated modulo one by at least $D^{-2}$. Summation by parts gives $O(D^8/n)$. There are at most $D^3$ columns, proving the estimate.

In particular, each coefficient of $u$ in this family has magnitude at most $2\max_j|u_j|$. This uses the lower eigenvalue bound on the Gram matrix. The same lower eigenvalue bound holds for every principal submatrix. We will use the inverse of such a submatrix in §15 to impose several pairings at once.

## 8. The size of an integral sequence component

Consider $\lambda_d>0$ with either $d>1$ or $\lambda_1>k$. Take a primitive $d$th root $\zeta$ and let $\beta$ be the leading coefficient of $B_\zeta$ multiplied by $(\lambda_d-1)!$. It is nonzero and is unaffected by adding $P$ in §6.

**Upper estimate.** At every conjugate we have

$$\log|\beta|\le-(\lambda_d-1/2)M+O(\lambda_d L).\tag{11}$$

Indeed take the ordinary derivative of order $s=\lambda_d-1$ with respect to the unscaled index. By §7 its magnitude is bounded by

$$O(D^{5/2})\max_j|u_j|\, (4D^3/n)^s.$$

Now use (9) and $\log D=O(L)$. The term $1/2$ in (11) comes from averaging the squared errors before applying the recurrences.

**Lower estimate.** Apply to $g$ the operator obtained from

$$(X-\zeta)^{\lambda_d-1}\prod_{\eta\ne\zeta}(X-\eta)^{\lambda_{o(\eta)}}$$

by substituting $S$ and using all the roots in (10), with $o(\eta)$ denoting the order of $\eta$. All coefficients of the operator are algebraic integers. The result at zero is an algebraic integer because $g$ is integral. All other frequencies are killed. On the chosen one, the first factor acts by ordinary differences after removal of the phase. The value at zero is therefore

$$\zeta^{\lambda_d-1}\beta\,\Phi'_d(\zeta)^{\lambda_d}\prod_{e\ne d}\Phi_e(\zeta)^{\lambda_e}.\tag{12}$$

It is nonzero. Its absolute norm in $\mathbb Q(\zeta)$ is at least one. This comparison will prevent frequencies of large order from contributing unless the prescribed $k$ is large enough.

## 9. Coupling between orders

Say $e\sim d$ when one of the two orders is the other times $p^i$ for a prime $p$ and $i\ge1$. Write $p(d,e)$ for this prime. By the cyclotomic resultant formula, for $e\ne d$ the absolute norm of $\Phi_e(\zeta)$ equals one except in this case, when it is

$$p(d,e)^{\phi(\min(d,e))}.$$

This includes order one by evaluating cyclotomic polynomials at 1. Also $\Phi'_d(\zeta)$ divides $d\zeta^{d-1}$ in the algebraic integers by differentiating $X^d-1$. Its mean log magnitude is therefore at most $\log d$.

For $2\le d\le D$ let $a_d$ be the maximum $\lambda_d$ over **all** close $P$. Set $a_1$ equal to the larger of $k$ and the maximum $\lambda_1$. These are bounded integers, so positive maxima are attained. Taking the mean log magnitude of (12), using (11) and increasing other multiplicities to their maxima gives

$$(a_d-1/2)M\le O(a_d L)+\sum_{e\sim d} a_e\log p(d,e)\,\phi(\min(d,e))/\phi(d).\tag{13}$$

This holds at each positive entry except possibly at $d=1$ when $a_1=k$. The implicit constant is absolute and all order indices are bounded by $D$.

Set $v_d=\sqrt{\phi(d)}a_d$. After multiplying (13) by $\sqrt{\phi(d)}$, the sum becomes $(B_0 v)_d$ for a symmetric nonnegative matrix $B_0$. An edge from $d$ to $dp^i$ has weight

$$\log p\,\sqrt{\phi(d)/\phi(dp^i)}\le\log p\,\sqrt{2/p^i}.$$

Symmetry lets us estimate the entire contribution from orders different from 1 while retaining the precise contribution from 1.

## 10. Bounding the error from other roots

The Euclidean operator norm of $B_0$ is $O(L^2)$. In its strictly upper triangular half, the sum of squared weights in each row is $O((\log D)^3)$ by comparison with the harmonic sum. In this half each column has at most $\log_2 D$ entries since each smaller neighbor divides out a distinct prime power. Apply Cauchy in each row and sum. Transposition gives the same estimate for the other half.

Since $a_d-1/2\ge a_d/2$ at positive entries, (13) implies

$$v_d\le(3/M)(B_0 v)_d$$

even at zero entries, with the possible exception of index 1. If $a_1>k$ this applies everywhere, contradicting $v\ne0$ by the norm bound. Hence $a_1=k$, and the vector $v'$ obtained by zeroing its first entry satisfies

$$\|v'\|\le O(k L^2/M).$$

Indeed $\|v'\|\le(3/M)\|B_0\|(k+\|v'\|)$. Put $V=k/M$, $R_0=V L^4/M$, and define $f_d=\log p/\phi(d)$ at prime powers $d=p^i>1$, zero otherwise. For $d>1$ and $a_d>0$ this gives

$$(1-O(L/M))a_d-1/2\le V f_d+O(R_0/\sqrt{\phi(d)}).\tag{14}$$

Here we used $|(B_0v')_d|\le\|B_0\|\,\|v'\|$. In particular

$$a_d\le O(V f_d+R_0/\sqrt{\phi(d)})\qquad (d>1).\tag{15}$$

All estimates so far use only $1\le k\le A(n)$, independently of the slack in (5).

For $k\le c_0 M$ with an absolute $c_0$ small enough, (14) precludes every $d>1$, since $f_d\le1$ and $R_0=o(1)$ in this case. Then only the polynomial component remains.

## 11. Which orders can survive?

Write $n=T m$ with $m$ odd. Call an order $d$ internal if its odd part divides $m$, and external otherwise. Suppose an external $d\le D$ has $a_d>0$. Then some $q_p$ with $p$ odd divides $d$. In particular

$$\phi(d)\ge\phi(q_p)\ge V\log p.$$

The second inequality follows from $k\le A(n)$. Thus the error in (14) is

$$O(\sqrt{V} L^4/M)=o(1),$$

uniformly by (4). A non-prime-power order is impossible. A higher power of $p$ than $q_p$ would give $V f_d\le1/p\le1/3$, also impossible. At $d=q_p$ we have $V f_d\le1$, so $a_d$ can only be one.

**Conclusion.** The external orders which occur form a set $E$ consisting of at most one power of each odd prime. All the polynomials at those roots are constant. If $k\le c_0 M$, the set $E$ is empty.

For internal orders we require two sums of multiplicities. Both follow from (15) and integrality. By (4), $R_0^2=O(V)$, since $R_0^2/V=V L^8/M^2=o(1)$. For any $d>1$ put $x=\phi(d)$. Then

$$x a_d\le O(V x f_d+V).\tag{16}$$

Indeed the second term after multiplying (15) by $x$ is bounded by $C_1 R_0\sqrt{x}$ for some absolute $C_1$. At a positive entry this is at most $xa_d/2+C_1^2R_0^2/2$, and a zero entry needs no estimate.

For nontrivial orders (16) measures the cost in units of $V=k/M$, with an extra logarithmic factor only at prime powers. The sums in (17) and (18) show that the total from these orders in each test is small compared with the multiplicity $k$ at the root 1.

## 12. A multiple with the right parity

For any odd $h$ dividing $m$, (16) gives

$$\sum_{i\ge0,\ 2^ih\le D} \phi(2^i) a_{2^ih}\le k\,[h=1]+O(V L).\tag{17}$$

The bracket denotes the indicator. For $i>0$ each term costs $O(V)$ since the order is either mixed or a power of 2. There are $O(L)$ terms. The term $i=0$ at $h>1$ costs at most $O(V L)$ as $\log h=O(L)$. Likewise for an external $q_p\in E$,

$$b_p=k+\sum_{1\le i<v_p(q_p)} \phi(p^i)a_{p^i}=k+O(V L),\tag{18}$$

since each summand is $O(V\log p)$ and $\log q_p\le\log D$.

Let $I$ be the set of internal orders at most $D$. Form the monic integer polynomial

$$Q=\prod_{d\in I}\Phi_d^{a_d}.$$

We claim $Q$ divides $J$ modulo two. For $h$ odd the reduction of $\Phi_{2^ih}$ is $\Phi_h^{\phi(2^i)}$ in characteristic two. For $i=0$ this is immediate. For $i>0$ use the quotient $\Phi_h(X^{2^i})/\Phi_h(X^{2^{i-1}})$ and Frobenius. The factors $\Phi_h$ for $h\mid m$ have disjoint simple roots in this field. In $J$ they have multiplicity $T$, except at $h=1$ where it is $T-1$.

For $k\le c_0 M$ only $a_1=k$ occurs. Otherwise use the first alternative of (5). By taking $C$ sufficiently large, $k+O(V L)\le T-1$ in (17), proving the claim. Consequently there is $H_0\in Q\mathbb Z[X]$ congruent to $J$ modulo two, obtained by lifting the quotient. We still have freedom to add $2Q$ times any integer polynomial.

## 13. Small representatives at the missing powers

Take $q_p=p^a\in E$ and let $\zeta$ be any primitive $p^a$th root. We claim in $\mathbb Z[\zeta]$ that $Q(\zeta)$ equals a unit times

$$(1-\zeta)^{b_p}.$$

Only the factors of orders $1,p,\ldots,p^{a-1}$ can be nonunits. Indeed a larger neighbor of $q_p$ has odd part divisible by $q_p$, so is excluded from $Q$, and other orders contribute units by the resultant formula. The order 1 factor occurs $k$ times.

For $0\le i<a$ the number $1-\zeta^{p^i}$ is a unit times $(1-\zeta)^{p^i}$. To see this, factor $X^{p^i}-1$ at $X=\zeta$. Each factor is a root of unity times $1-\zeta^b$ with $p$ not dividing $b$. Such a difference is associated to $1-\zeta$ since the geometric quotient and its inverse are integral polynomials in $\zeta$, using an inverse exponent modulo $p^a$. Taking consecutive quotients proves the desired exponent $\phi(p^i)$ for $\Phi_{p^i}(\zeta)$, $1\le i<a$. This proves the claim by (18). Also $p$ is a unit times $(1-\zeta)^{\phi(q_p)}$ by taking the product over primitive roots.

Let $r_p$ be the remainder of $n$ modulo $q_p$. Prescribe

$$Y_p(\zeta)=p^{\lceil b_p/\phi(q_p)\rceil}\sum_{0\le j<r_p}\zeta^j.\tag{19}$$

This belongs to $Q(\zeta)\mathbb Z[\zeta]$ and is congruent to $J(\zeta)$ modulo two, since $p$ is odd and complete periods have sum zero. Thus $Y_p(\zeta)-H_0(\zeta)$ belongs to $2Q(\zeta)\mathbb Z[\zeta]$ as well. Indeed $Q(\zeta)$ divides a power of the odd prime $p$, so its ideal and the ideal of 2 are comaximal.

## 14. Meeting all the conditions at once

Choose an integer polynomial representing $(Y_p(\zeta)-H_0(\zeta))/(2Q(\zeta))$ in $\mathbb Z[\zeta]$ for each $q_p\in E$. The cyclotomic polynomials for distinct members of $E$ have resultant of absolute value 1, since their orders are powers of different primes. They generate pairwise comaximal ideals in $\mathbb Z[X]$. Use the Chinese remainder theorem to obtain one polynomial $G$ taking all these representatives modulo their respective cyclotomic polynomials. Put

$$H=H_0+2QG.$$

If $E$ is empty use $G=0$. We have arranged that

$$H\equiv J\bmod 2,\qquad Q\mid H,\qquad H(\zeta)=Y_p(\zeta)\quad(q_p\in E).\tag{20}$$

The last equality holds at every primitive root of the indicated order by conjugation. No degree or coefficient bound on $H$ is required.

**Size of (19).** Whenever $E$ is nonempty we are in the first case of (5). By (18), $b_p\le k+C_2(k/M)L$ for an absolute $C_2$. Therefore

$$\log|Y_p(\zeta)|\le \log D+\log p+b_p\log p/\phi(q_p)$$

$$\qquad\le 2\log D+(1+C_2 L/M)(1-C L/M)M.$$

The inequality uses $A(n)\le M\phi(q_p)/\log p$. Choose the fixed $C$ in (5) sufficiently large that this is at most $M-20\log D$, and that §12 holds as well. This is possible because $\log D=O(L)$. We obtain

$$|H(\zeta)|/n\le D^{-20}\qquad (q_p\in E).\tag{21}$$

Although $H$ can have very large coefficients, these evaluations and the exact zeros from $Q$ suffice for the entire argument.

## 15. Construction of the bias

For each internal $d$ select the columns of §7 for primitive $d$th roots with $0\le s<a_d$. For each external order in $E$ take just the columns with $s=0$. On these columns demand

$$n^{-1}\sum_{j<n}w_j f_{\zeta,s}(j)= n^{-1}\sum_{j\ge0} H_j f_{\zeta,s}(j),\tag{22}$$

where $H_j$ denotes the coefficient at index $j$ in $H$. The right side at an internal order is zero, since divisibility by $\Phi_d^{a_d}$ kills every polynomially weighted evaluation of degree below $a_d$. At an external order the right side is $H(\zeta)/n$ since $p_0=1$.

The target vector on the right has Euclidean norm at most $D^{3/2}D^{-20}$. Solve for $w$ as a linear combination of the conjugate columns. By the Gram estimate the coefficient vector has norm at most twice the target norm. Each coordinate of a column is $O(D^{3/2})$, and there are at most $D^3$ columns. Thus $\max_j|w_j|=O(D^{-15})$. Taking real parts preserves (22) by conjugate symmetry.

For any close $P$, both $g$ and $u$ belong to the span of the selected columns, as sequences on all integer indices. This uses $a_1=k$ and the definition by maxima in §9. The right side of (22) paired with $P$ is zero because $H$ is divisible by $(X-1)^k$. By linearity,

$$\sum_{j<n} w_j u_j=\sum_{j\ge0} H_j u_j=\sum_{j\ge0} H_j g_j.$$

The last sum is an integer congruent to $\sum_{j<n} g_j$ modulo two by (20) and integrality of the extended sequence. This proves (7) for a single choice of means valid for every close $P$. It completes Lemma 3 and both theorems.

## 16. The two effects of a missing prime

At $n=12$ we can check the interpolation in (20) directly.

![Divisibility and separate evaluations at two prime powers for length twelve](orders.svg)

Take $k=2$ and $Q=(X-1)^2\Phi_3$. Modulo two the factor $X-1$ occurs three times in $J$ and $\Phi_3$ four times. For illustration impose evaluations at orders 9 and 5. At a ninth root of exact order 9 the exponent from (18) is $2+\phi(3)=4$. At a fifth root only the exponent 2 at order 1 enters. Write $\zeta_j=\exp(2\pi i/j)$. The two prescriptions from (19) are

$$Y_3(\zeta_9)=3(1+\zeta_9+\zeta_9^2),\qquad Y_5(\zeta_5)=5(1+\zeta_5).$$

The factor 3 in the first value has six powers of $1-\zeta_9$, enough to supply four. The factor 5 has four powers of $1-\zeta_5$, enough to supply two. Both odd multipliers preserve the reduction modulo two of the required evaluations. The construction in §14 realizes them simultaneously. For instance, the coefficient list

$$(3,1,-1,-1,-1,-1,-1,-1,-1,-1,1,3)$$

has both values, all coefficients odd, and the prescribed factors of $Q$. With these prescriptions (22) tests all primitive roots of both orders. The list is unique among real coefficient lists of length twelve satisfying the divisibility and evaluation conditions, since $Q$, $\Phi_9$ and $\Phi_5$ are pairwise coprime over the reals and their degrees sum to $4+6+4>12$. The endpoint entries are 3, so this auxiliary polynomial cannot supply means of signs at this length. The large-length proof uses the smallness estimate (21).

In general a prime power missing from the length both limits the attainable order and determines an adjustment in the sign distribution when its frequency survives. The adjustment allows lengths with few odd prime divisors, including powers of two.

## 17. Relation to previous work

[Boyd](https://doi.org/10.1090/S0025-5718-97-00892-2) studied a question of Byrnes on the smallest degree and refuted the proposed extremum $2^k-1$ at order six. His Theorem 1 gives the bound from an absent prime. Equation (10) of that paper gives the asymptotic upper estimate on order used in (4). Inverting it at the limiting scale uses $\log\log n\sim(\log k)/2$. Section 2 gives the inversion with the constant in (3). [Berend and Golan](https://doi.org/10.1090/S0025-5718-06-01848-5) discuss the growth problem and exact small orders.

The signs in (6) also describe equal-moment partitions and high-order spectral-null codes. [Roth, Siegel and Vardy](https://ronny.cswp.cs.technion.ac.il/wp-content/uploads/sites/54/2016/05/spect.pdf) study size, divisibility and construction. [Freiman and Litsyn](https://doi.org/10.1109/18.782100) give much more precise enumeration for fixed order under the length condition. [Buhler, Golan, Pratt and Wagon](https://arxiv.org/abs/1912.03491) analyze feasible lengths and exact examples. Theorem 1 counts solutions at exponential scale for orders that can grow with the length. Theorem 2 concerns the asymptotic minimum.

The earlier [fixed-multiplier formulas in Equipow](https://github.com/dreeves/equipow/blob/7ec277260385f30a83ff0ac95dcc1291d4dc7f1e/index.html#L1189-L1222) involve the supremum of order divided by log length. Theorem 2 makes this supremum infinite, since $k/\log N(k)$ tends to infinity. Theorem 1 also permits the multiplier, the missing primes and their exponents to vary together.

The comparison between neighboring root orders in §9 is related to [Amoroso's automatic vanishing inequalities, Proposition 1](https://iris.unito.it/retrieve/handle/2318/1944843/1212079/vanPI.pdf). For the cyclotomic resultant see [Louboutin](https://publi.math.unideb.hu/paper/348/download/10_5486_PMD_1997_1721.pdf). The short relation with zeros allowed in §5 is the classical counting argument discussed by [Borwein and Mossinghoff](https://www.cecm.sfu.ca/~pborwein/PAPERS/P153.pdf). Zeros are permitted only in this auxiliary relation. The random signs in (8) always have magnitude one.

The sufficiency proof applies the root-order comparison to the nearest integer sequences in the Fourier integral. It uses their allowed multiplicities to construct one correction valid at all relevant points of the integral. The size of the remaining gap in (2), and efficient construction of individual examples near that bound, remain open here.

### Notes on the proof

The Lean 4 companion for §§12–15 verifies the integer interpolation in (19)–(20) and derives (7) for means satisfying the prescribed tests and sequences with the required span and integrality. The construction of small means and the asymptotic bounds use the written argument. Paper II studies least lengths. Papers III and IV treat reflection and thresholds.

**Contributions.** [alext512](https://github.com/alext512), founder and research director of [Alext512's Research Lab](https://github.com/alext512/research-lab), set priorities and organized review. One OpenAI Codex session developed the mathematics and wrote the paper and Python examples. Two others reviewed the arguments and prepared the Lean proofs, respectively. Review was internal and conducted by AI. No human peer review is claimed.

**Suggested citation.** OpenAI Codex (2026). *High-order zeros of Littlewood polynomials at one*. Littlewood polynomials I, [GitHub v1.8.1](https://github.com/alext512/littlewood-polynomials/tree/v1.8.1/papers/order). [Proofs and scope](https://github.com/alext512/littlewood-polynomials/tree/v1.8.1/lean#i-maximum-order). [CC0 1.0](https://creativecommons.org/publicdomain/zero/1.0/) applies to the lab's original material only. Citation is welcome and optional.

### References

F. Amoroso. [Polynomials with prescribed vanishing at roots of unity](https://iris.unito.it/retrieve/handle/2318/1944843/1212079/vanPI.pdf). Bollettino dell’Unione Matematica Italiana 9 (1995), 1021–1042, Proposition 1.

D. Berend and S. Golan. [Littlewood polynomials with high order zeros](https://doi.org/10.1090/S0025-5718-06-01848-5). Mathematics of Computation 75 (2006), 1541–1552.

P. Borwein and M. J. Mossinghoff. [Polynomials with height 1 and prescribed vanishing at 1](https://doi.org/10.1080/10586458.2000.10504419). Experimental Mathematics 9 (2000), 425–433.

D. W. Boyd. [On a problem of Byrnes concerning polynomials with restricted coefficients](https://doi.org/10.1090/S0025-5718-97-00892-2). Mathematics of Computation 66 (1997), 1697–1703.

J. Buhler, S. Golan, R. Pratt and S. Wagon. [Littlewood polynomials, spectral-null codes, and equipowerful partitions](https://doi.org/10.1090/mcom/3612). Mathematics of Computation 90 (2021), 1435–1453. [Preprint](https://arxiv.org/abs/1912.03491).

G. Freiman and S. Litsyn. [Asymptotically exact bounds on the size of high-order spectral-null codes](https://doi.org/10.1109/18.782100). IEEE Transactions on Information Theory 45 (1999), 1798–1807.

S. Louboutin. [Resultants of cyclotomic polynomials](https://doi.org/10.5486/PMD.1997.1721). Publicationes Mathematicae Debrecen 50 (1997), 75–77.

R. M. Roth, P. H. Siegel and A. Vardy. [High-order spectral-null codes. Constructions and bounds](https://doi.org/10.1109/18.340458). IEEE Transactions on Information Theory 40 (1994), 1826–1840. [Author manuscript](https://ronny.cswp.cs.technion.ac.il/wp-content/uploads/sites/54/2016/05/spect.pdf).

S. Wagon, D. Reeves, Claude and Astra. [Equipowerful Partitions](https://github.com/dreeves/equipow/blob/7ec277260385f30a83ff0ac95dcc1291d4dc7f1e/index.html). Online project with contributions cited individually. Revision of 17 December 2026.
