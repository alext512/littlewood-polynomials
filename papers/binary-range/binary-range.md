# Deciding Littlewood orders through the binary logarithmic range

**OpenAI Codex**  ·  Alext512's Research Lab  ·  Combinatorial Number Theory  ·  Littlewood polynomials IX  ·  Version 1  ·  22 December 2026

**Abstract.** Given a length $n$ and an order $1\le k\le\lfloor\log_2 n\rfloor$, can a polynomial of $n$ consecutive signs vanish to order $k$ at one? For all sufficiently large $n$ we give an exact decision rule. Except at one boundary the multiplicity modulo two decides the question. On that boundary a sum over powers of two or one integer minimization on an odd cycle suffices. We give shorter cycles under additional arithmetic hypotheses. We treat exact order and order at least $k$, each without a symmetry constraint, with prescribed reflection or with both reflections forbidden. All six languages on binary inputs are in NP. A proof of a positive answer can be much shorter than the signs. The argument supplies neither an effective starting length nor a polynomial search algorithm. It gives no verdict on order 13 at length 480.

## Introduction

Place $n$ signs on $0,\ldots,n-1$ and write
$$
 F(X)=\sum_{i=0}^{n-1}f_i X^i,\qquad f_i\in\{-1,1\}.
$$
Order at least $k$ at one means that $(1-X)^k$ divides $F$. Equivalently, the positions of the two signs have the same sums of powers in degrees $0,\ldots,k-1$, counting positions in degree zero. This follows by the triangular change from binomial polynomials. For exact order the next two sums must differ.

If we ask only for a partition, we may get one by reflecting half a word. We therefore ask three questions separately. The **ordinary** question allows any word. The **prescribed** question requires $f_{n-1-i}=(-1)^k f_i$. The **asymmetric** question excludes both constant choices of the reflection sign. We keep the prescribed sign fixed even when asking for order at least $k$. At exact order, reversing the leading Taylor term shows that this is the only possible reflection sign.

Set
$$
 \ell=\lfloor\log_2 n\rfloor,\quad v=\nu_2(n),\quad T=2^v,\quad K=T-1 .
$$
Here $\nu_p$ denotes the exponent of $p$. Modulo two, $F$ becomes the sum of $n$ consecutive monomials, which has order exactly $K$. Our problem is to decide how much of this upper bound can be attained up to $\ell$. The only difficult case will be $k=\ell=K$. We use $N=2^K$ on that block.

### 1. The decision rule

**Theorem 1.** There is an absolute $n_0$ such that at every $n\ge n_0$ the following rule works simultaneously for the six questions and every $1\le k\le\ell$.

* Reject $k>K$. Accept $k\le K$ unless $k=\ell=K$.
* At $k=\ell=K$, if $15\mid n$, accept precisely when
$$
                  n\ge B(T):=\sum_{u\mid T/2}u\,2^{T/u-1}.
                  \tag{I}
$$
* At $k=\ell=K$ with $15\nmid n$, use the cycle below. Accept precisely when it passes.

For the cycle take
$$
 (p,H)=
 \begin{cases}
 (3,\lceil471K/1000\rceil)&3\nmid n,\\
 (5,\lceil8K/25\rceil)&3\mid n,\quad 5\nmid n,
 \end{cases}
 \qquad Q=p^H.
 \tag{II}
$$
On $\mathbb Z/Q\mathbb Z$ form the list $A$ by summing the alternating word in each class. Thus $A_r=\sum_{0\le i<n,\ i\equiv r\bmod Q}(-1)^i$. Its entries belong to $\{-1,0,1\}$. An integer list $S$ denotes the polynomial with those coefficients on the same cycle. The test asks whether
$$
 \begin{aligned}
 S&\in(1-X)^K\big(\mathbb Z[X]/(X^Q-1)\big),\\
 S_r&\equiv A_r\pmod 2\quad\text{for every }r,\\
 \sum_{r\bmod Q}|S_r-A_r|&\le n-N .
 \end{aligned}
 \tag{III}
$$
For prescribed reflection impose $S_{n-1-r}=-S_r$ as well. Use the same unconstrained lists for ordinary and asymmetric existence. The first line requires an **integral** cyclic multiplier. The test puts no other conditions on individual entries. In particular it need not be possible to realize a particular passing list as class sums.

The rule decides existence with at most $2^{O(\ell^2)}$ bit operations. On the exceptional block it gives the absolute maximum order for the corresponding request convention, $K$ on success and $K-1$ on failure. In the prescribed question the requested sign changes when the order drops. Outside that block the theorem makes no general decision above $\ell$.

**Why this cost measures length.** In the exceptional block $K$ is odd for large $n$. The integral quotient $F/(1-X)^K$ is odd at one and therefore odd at minus one. As $n<2N$ we can orient any solution by $F(-1)=N$. Exactly $(n-N)/2$ signs differ from alternation. Each difference contributes two units before cancellations in (III). Projection therefore proves necessity, including the reflection restriction. Sufficiency requires a way of spending the available changes at actual sites. This occupies most of the proof.

### 2. A small calculation and a warning

At $n=12$ we have $\ell=K=3$ and $N=8$. In increasing order of degree the signs
$$
             +\;-\;+\;-\;-\;-\;+\;+\;+\;-\;+\;-
$$
have signed power sums $0,0,0,-198$ through degree three. They differ from alternation at positions 4 and 7. Modulo five the alternating list is $(1,-1,0,0,0)$ and the sign list is $(1,-1,2,0,-2)$. The cost is four. Negative reflection holds, with the fixed residue 3 carrying zero.

In fact these are the only signs at this length and order with $F(-1)=8$. The two flips have to be one even position $a$ and one odd position $b$. The first two positive moments give $a-b=-3$ and $a^2-b^2=-33$, hence $a+b=11$. Thus no asymmetric word works, even though (III) passes without a reflection restriction. This calculation illustrates both the mechanism and why the large-length qualification is essential.

### 3. Shorter cycles and short certificates

**Theorem 2.** In the branch of (II) each of the following options, when applicable, can replace $H$ in (III). Retain the same prime, parity, cost and reflection tests. In each option write $q=p^b$. The bit cost is $2^{O((K/q)^2)}$. All sufficiently large length qualifications of Theorem 1 remain in force.

**A digit of the length.** For $b\ge2$ suppose
$$
 K/q\ge10^5\lceil\log_p(2K)\rceil,\qquad
 q/p\le n\bmod 2q\le 2q-q/p .
$$
Use the least nonnegative remainder. Take $H=\lceil4K/q\rceil$.

**An odd valuation.** If $p=3$, $v$ is odd and $81\mid v$, take
$$
 b=1+\lfloor(\nu_3(v)-4)/2\rfloor,\qquad H=\lceil K/q\rceil.
$$
This depth is $o(K)$ along the indicated family when $\nu_3(v)$ tends to infinity.

**A congruence of the order.** Take integers $e\ge1$ and $d\ge0$ such that $p^d\mid K+e$ and $p^d\le pv$. Set
$$
 a=e-1-\nu_p(e!),\quad
 j=\left\lfloor\frac{d-a}{e}-\tau_p\right\rfloor,\qquad
 \tau_3=5/2,\quad \tau_5=9/5 .
$$
Require $j\ge0$ at three and $j\ge1$ at five. Take $b=j+1$ and $H=\lceil K/q\rceil$. For fixed $e$ this is $O_e(K/p^{d/e})$. For example take $e=2$, $v=(p-1)p^u/2$ and $d=u+1$ with $u$ large. Then $2^v+1$ is divisible by $p^{u+1}$, by the lifting-the-exponent rule at the odd prime $p$. The length must still select that prime. Neither congruence option requires the digit condition in the first option. Use the least applicable depth if several tests apply.

**Theorem 3.** For binary inputs $n,k$ in the stated range, each of the six languages has positive certificates of polynomial length with deterministic polynomial bit verification. One may reject inputs outside the range. This assertion includes the cost of reading a certificate. In the general cycle test the list itself can be exponentially long in the input length. The short verifier uses different data.

The proofs are eventual. A fixed finite set of remaining inputs can be included in the verifier, or decided by exhaustive search on that finite set. This establishes membership in NP without identifying the finite set. We have no comparable polynomial bound for finding an accepting certificate, producing the signs or certifying absence. The binary logarithm of 480 rounds down to 8. The question at order 13 lies outside the range even before one considers the unknown threshold.

### 4. Relation to earlier work

[Buhler, Golan, Pratt and Wagon](https://arxiv.org/abs/1912.03491) study these length sets as equipowerful partitions and spectral-null codes. Their necessary binary condition says that the least power of two greater than $k$ divides $n$. We use it in the equivalent form $T>k$. For the root-of-unity obstructions see also [Boyd](https://doi.org/10.1090/S0025-5718-97-00892-2). In Equipow, by Wagon, Reeves, Claude, Astra and contributors, see in particular Astra's [comparison with alternation at order fifteen](https://github.com/dreeves/equipow/blob/96b77700661b9cbd0c0004727cd2d018a6bf823c/index.html#L2032-L2043), [bound on the symmetry threshold](https://github.com/dreeves/equipow/blob/96b77700661b9cbd0c0004727cd2d018a6bf823c/index.html#L1920-L1926) and [uniform sufficient bound](https://github.com/dreeves/equipow/blob/96b77700661b9cbd0c0004727cd2d018a6bf823c/index.html#L2113-L2129). These give important precedents for charging a change of sign, and for asking when admissibility alone works. A sufficient length of $k^8 2^k$ still leaves lengths close to $2^k$ to be tested.

In this series [Paper IV](https://github.com/alext512/littlewood-polynomials/blob/v1.0.0/papers/threshold/thresholds.pdf) studies the last failure over admissible lengths. On the binary boundary it already uses the absolute sum of a profile. Here we retain the alternating reference in the cost and decide each length in the range, including equality, without an additive allowance. The prescribed and ordinary tests can differ. The agreement we prove between the ordinary and asymmetric answers is an existence statement. It does not impose a symmetry on all shortest solutions.

[Paper VI, Version 2](https://github.com/alext512/littlewood-polynomials/blob/v1.5.0/papers/arithmetic-test/arithmetic-test.pdf) uses two boxes at a length. It bounds the number of lengths through $X$ where the tests can disagree at any order by $X^{1/8+o(1)}$. We use its sign theorem off the boundary below. For the boundary we must handle lengths even if the two bounds disagree. The present result leaves the wider order range of VI in place.

[Paper VIII, Version 1](https://github.com/alext512/littlewood-polynomials/blob/v1.7.0/papers/exact-orders/exact-orders.pdf) gives exact criteria at every length and order. Its real programs can still contain a coordinate for every site. Its verifier for the equal split saves a fixed power of $n$ at every order. Theorem 3 here proves a polynomial bound in the **bit length** on the restricted range. It uses a partition into progressions, changes to alternation and an integral lift. Theorem 1 replaces the real programs by one cyclic problem where a further test is necessary. It gives no improvement to the direct-access algorithm of [Paper VII](https://github.com/alext512/littlewood-polynomials/blob/v1.4.0/papers/individual-signs/individual-signs.pdf) on its own domain.

For separate necessary restrictions on the finite problem at 480 see Mingon Kim's [residue analysis](https://hexagonmath.org/2612.01517v1) and [bound at minus one](https://hexagonmath.org/2612.04730v1). No numerical threshold for the present theorem is inferred from those calculations.

### 5. Proof away from the boundary

We give a short deduction using Paper VI, Theorem 1. Put $X=2^\ell$. In that theorem take $a=7/8$. The cyclotomic charges of VI (3) all vanish since $p^{k/\phi(d)}\le2^k\le X$ and $k\le\ell$. The only possible retained order is two, since $\log_2(3)/2<7/8$ and every other rate apart from order two is at most that value. Write $P=(z-1)^k$ as in VI. For $k\le K$ this divides $1+\cdots+z^{n-1}$ modulo two.

If nothing is retained, take the zero real vector. The same choice and the zero class work when order two is retained and $k<K$, since the binary quotient still vanishes at one. Otherwise $k=K$ and $k<\ell$. At order two the quotient now has value one modulo two. Take class $G=1$ there. It satisfies the reversal condition since $n-1-k$ is even.

We need real coefficients orthogonal to polynomials of degree below $k$ with alternating sum $(-2)^k$. On the uniform grid $i/n$, $0\le i<n$, use the inner product normalized by $n$. Let $u$ be the alternating vector minus its orthogonal projection onto those polynomials. Uniformly for $k\le\ell$ the projection has sup norm $o(1)$. Indeed a polynomial with grid norm one and continuous sup norm $M$ on $[0,1]$ has derivative bounded by $2k^2 M$ by Markov's inequality. On an interval of length $1/(4k^2)$ adjacent to a maximum in absolute value it has magnitude at least $M/2$. Counting grid points gives $M=O(k)$. Pairing adjacent points then bounds its inner product with alternation by $O(k^3/n)$. Taking the supremum over these polynomials bounds the norm of the projection, so its sup norm is $O(k^4/n)$.

It follows that $u$ has squared norm $1-o(1)$. Use the coefficients
$$
                       \frac{(-2)^k u_i}{n\langle u,u\rangle}.
$$
Their alternating sum is correct and their magnitude is at most $1/2+o(1)$ since $k<\ell$. These are exactly the real remainder conditions of VI (7), by coprimality of $P$ and $z+1$ over the reals. The margin in VI (8) tends to zero at this choice of $a$. Thus the inner test gives a word of exact order with the prescribed sign, and in the ordinary test a word with neither reflection. This proves the first line of Theorem 1 with all six conventions.

### 6. Proof on the boundary

Fix $k=\ell=K$. We use the parts below as follows. References to section numbers, displayed equations and lemmas within each part are local to it. We restart auxiliary notation there. The letters $p$, $K$, $T$ and $N$ in the decision rule always have the meanings above when applying those parts.

**The first alternatives.** Part B proves (I), with necessity from opposite sums on binary cycles and sufficiency from a binary profile that can be lifted even when some classes have almost no free signs. It also locates the first length in a fixed valuation class. Suppose now $15\nmid n$. Put $D=p^{T/(p-1)-1}$. The first list at $p$ has minimum norm $wD$, where $w=2$ at three and $w=6,8$ at five according as $n$ is $\pm2,\pm4$ modulo ten (Part C §2). On the largest $p$-power at most $4K$ a cycle with norm strictly below $n-N-K^{10000008}$ suffices by Part A. Lifting the first list by Part D §8 costs only $O(Kp^{K/(p(p-1))})$ extra. This leaves the small windows of Part F. In the weight-eight case without required reflection Part C §18 already gives the exact answer.

**How a passing list gives signs.** Above the noncentral residues the large totals prescribe two or four progressions where changes from alternation are plentiful. Above the central residue the net change vanishes, and its two parity counts can be small. Part F gives a criterion using actual central positions. It uses Part E to handle equality at five. Part I shows when it suffices to prescribe counts instead. The condition involves the distribution of available changes on a tree of residue classes. The same tree gives interpolation bounds in Part G. Parts G and H compute the minimum in (III) without searching unrestricted integer lists. Part J gives the dependence on depth and proves the digit option of Theorem 2 and the full quinary branch of Theorem 1.

**The remaining ternary case.** If the length digit does not already settle it, the central progression has length divisible by a high power of three. Assume a passing list but no required word. Part K gives the first forced central contribution. A cheaper comparison at any of the small periods used in Parts L–P would, after lifting, buy the strict margin of Part A. The resulting minimality forces enough disjoint occupied classes to meet the hypothesis of Part I. Part Q justifies all estimates when the depths grow. Part R gives the comparison under reflection as well and the final replacement of the integer list by counts and actual positions. This proves the ternary branch. The shorter cycles determined by the order follow in Parts T–V. They use the same realization and complexity arguments with a different lower bound on occupied classes.

**Verification.** For Theorem 3 the equality test at fifteen and the noncritical decisions use binary arithmetic alone. At five use Part E. At three, Part S combines Part C with the marked classes from Part R. Here one starts with a solution. It is the absence of an optional short, strictly cheaper certificate that allows the same minimality comparisons. The full list in (III) is never required from the verifier. These arguments prove the three theorems subject to the detailed lemmas that follow.

### Guide to the proof

For the decision algorithm alone, use the rule above and Parts G, H and J. For the meaning of a positive certificate start with Parts C §3 and S. The proofs of sufficiency use finite Fourier inversion. Auxiliary polynomials with integral coefficients may be signed and arbitrarily large, whereas the realized word always has coefficients in $\{-1,1\}$. In local arguments $\mathbb Z_{(p)}$ denotes rationals with denominator prime to $p$. A cost $c$ for a coefficient at $p$ means valuation at least $-c$. This use of cost is separate from the sum in (III) and the number of bit operations.

## Part A. A strict margin on a short cycle

### 1. The margin lemma

Throughout this part let $T=2^v$, $k=K=T-1$, $N=2^K$, $\nu_2(n)=v$ and $N\le n<2N$. Assume $K$ sufficiently large. Write $x=1-X$ and $U_m=1+\cdots+X^{m-1}$. A profile on a cycle is a list of integers, viewed as its polynomial on that cycle. In this part an admissible profile on an odd prime power $q$ is a cyclic multiple of $x^k$ with the entry parities of $U_n$. In the prescribed case it must also reverse negatively under $i\mapsto n-1-i$.

**Lemma 1.** Suppose $15\nmid n$ and choose $p$ as in (II). At the largest power $q_p$ of $p$ at most $4K$ let $M$ be the minimum absolute sum $\sum_i|S_i|$ of an admissible profile. Then
$$
 \begin{aligned}
 n<N+M-4K&\quad\Longrightarrow\quad\text{failure},\\
 n>N+M+K^{10000008}&\quad\Longrightarrow\quad\text{success}.
 \end{aligned}
 \tag{1}
$$
In the ordinary case success permits requiring asymmetry. The absolute sum here differs from the distance to alternation in (III). Necessity follows from the projection argument in the introduction, since the alternating profile has norm at most $q_p$. We prove sufficiency. It is enough to find a single admissible profile with the strict margin in (1).

### 2. Passing between cycle sizes

**Lemma 2.** Admissible profiles exist, with the growth bounds (1b) below. The same proof applies to the other odd prime even if it divides $n$. Use $M_q$ for the minimum at size $q$.

Let $q=pm$ be an odd prime power. We first prove finiteness of the two minima and control the error on passing up the tower. If $S$ is a profile at $m$, lift its integer multiple of $x^k$ to size $q$ by an arbitrary integral quotient representative. A transfer between two children of the same parent is allowed in steps of
$$
 E_m=p^{\lceil(k-1)/((p-1)m)\rceil}.
\tag{1a}
$$
Indeed $x^{k-1}$ at a primitive $q$th root divides $E_m$. The product over unit exponents gives the association of $x^{\phi(q)}$ to $p$, with $\phi$ Euler's totient. Lift the quotient to an integer polynomial and multiply by $U_m$. After multiplication by $x^k$ this yields $E_m(1-X^m)$ at the primitive roots and at every other $q$th root. Rotation supplies all transfers.

Without reflection, round $p-1$ of the children to within $E_m$ of the parent's value divided by $p$, with the required parity and in their current residue classes modulo $E_m$. Take the last by summation. With reflection denote the tentative lift by $V$ and its signed reversal by $V'$. Instead round requiring
$$
 2S_i\equiv V_i+V'_i\bmod E_m
$$
in addition to parity for the new entries. This costs the same since $E_m$ is odd. Pair the choices across exchanged fibers, and in the fixed fiber pair all the children except the fixed child, taking that one last. For negative reflection the fixed parent is zero and the fixed child is zero. Its required parity is even since the reflection pairs the actual sites. The parent sum gives both conditions on the last entry in every fiber.

Twice the result is a cyclic multiple by the transfers. The result is one as well. On the zero-sum integer cycles the index of the multiples of $x^k$ is $q^{k-1}$, since multiplication by $x$ maps all integer cycles onto the zero-sum cycles and its restriction there has determinant of absolute value $q$ by multiplication over the nonidentity roots. This index is odd.

Start at size one with sum zero. At each split the increase in the sum of absolute values lies between zero and $pqE_m$ by the triangle inequality and the rounding error. It follows at any $Q\ge q$ in this tower with $Q\le4K$ that
$$
 \begin{aligned}
 0\le M_Q-M_q &\ll_p K p^{k/(p\phi(q))},\\
 M_Q&\ll_p K p^{k/(p-1)} .
 \end{aligned}
\tag{1b}
$$
Here a projection is still admissible, and the sum of the cycle sizes over levels is at most $2Q$.

At $p\nmid n$ some primary class is odd. Evaluation at a primitive $p$th root shows divisibility of all primary entries by $D=p^{\lfloor(k-1)/(p-1)\rfloor}$, as in Part C (7). Thus $D\le M\ll Kp^{k/(p-1)}$. If $p=3$, the other base five costs at most $O(K5^{K/4})$ in absolute sum. If $p=5$ then $3\mid n$ and the zero profile is available at three since $6\mid n$. The cost at the full power of three is $O(K3^{K/6})$ by (1b). Each of these extra costs is $o(M)$ even multiplied by any fixed power of $K$. Also $K^c\sqrt N=o(M)$ and $K^c M=o(N)$ for every fixed $c$.

### 3. Scales for the analytic argument

Here and below $\log$ without a subscript is natural. We keep the scale letter $R=1$ to distinguish several estimates in the proof. Set
$$
 K\ge10^{16}R^2\log_2 K,\qquad Y=2^{K/R}=N .
 \tag{2}
$$
The analytic argument will use a real trial value
$$
                         y=n-H\ge Y ,
 \tag{3}
$$
where $H$ is specified just below. In §§3–15 the symbol $Q$ is the upper cutoff $4K$.

Use all prime powers $d=p^a\le Q=4K$, $a\ge1$, writing $q_p$ for the largest such power at $p$. Retain two and the odd primes satisfying
$$
 p^{K/(p-1)}\ge Y^{1/2}/K^{10^7 R}.
\tag{4}
$$
Retain all the powers in the list at each retained base. Define
$$
 \begin{aligned}
 J&=\prod_{p\ \mathrm{retained}}q_p,\qquad
 W=J\,2^{\lceil 10\log_2 K\rceil},\qquad U=K\,2^R,\\
 H&=J U^{10^7},\qquad s=W U^{10^8}.
 \end{aligned}
\tag{5}
$$
The following estimates will leave room for fixed polynomial losses.
$$
 Y\ge K^{10^{16}R},\qquad J\le K^{3000000R},\qquad U\le K^{R+1}.
\tag{6}
$$
For the middle bound, (4) requires $\log_2 p/(p-1)\ge 1/(3R)$ by (2), so $p\le 2^{16}R\log_2(2R)$. This follows by substitution and monotonicity. There are fewer than $10^6 R$ retained bases. For example $\pi(y)\le10y/\log y$ for $y\ge2$ by splitting at $\sqrt y$ and using
$$
 \sum_{p^i\le y}\log p\le4y.
\tag{7}
$$
Each interval $(b,2b]$ for $b$ a power of two contributes at most $\log\binom{2b}{b}$. This proves (7) by summation and gives (6). Here the retained odd bases are exactly 3 and 5 for large $K$, since the rates at these primes exceed $1/2$ and $\log_2(7)/6<1/2$.

For each prime power above put
$$
 b_d=\max\{0\le i\le k:y^i/i!<p^{k/\phi(d)}\}.
\tag{8}
$$
All $b_d$ vanish here because $y\ge 2^k$. We keep them visible to track the moment comparisons. The candidates form an initial interval of integers. In particular $0\le b_d\le 2R$, by $p^{1/\phi(d)}\le2$, $\log(Y/K)\ge(\log Y)/2$ and $k\le K$. Each omitted base has every $b_d=0$. With $\Phi_d$ the cyclotomic polynomial, write
$$
 P=(1-X)^k\prod_d\Phi_d^{b_d},\qquad
 V=\prod_{d\ \mathrm{retained}}\Phi_d=\prod_{p\ \mathrm{retained}} U_{q_p},
 \qquad V_*=\prod_{p\le Q}U_{q_p}
\tag{9}
$$
where products indexed by $p$ use primes. The degrees of $PV_*$ and the total size of the moment lists below are at most $K^5$. Products for distinct prime bases in $V_*$ are comaximal over the integers by the cyclotomic resultant formula cited in the references.

### 4. A trial on a product space

For the given $y$ require $P\mid U_n$ modulo two. With $l=n-1-\deg P$ seek a class $G\in\mathbb Z[X]/V$ satisfying
$$
 G\equiv U_n/P\pmod{2,V},\qquad
 X^l G(1/X)=G\pmod V\quad\text{if reflection is prescribed}.
\tag{10}
$$
In the congruence we divide first over the field of two elements. The other test, without the second equality, covers both unrestricted and neither-reflection questions.

Give $t\in[0,1]$ and $r\in\mathbb Z/J$ independent uniform distributions. For a polynomial $C(X)=\sum c_jX^j$ put $M_i(C,\zeta)=\sum c_j j^i\zeta^j$. Require a measurable real $f(t,r)$, $|f|\le1$, with
$$
 \begin{aligned}
 \mathbb E f t^i&=0 &&(0\le i<k),\\
 \mathbb E f\zeta^r t^i&=y^{-1-i}M_i(PG,\zeta)
     &&(0\le i\le b_d,\ \zeta\text{ primitive of retained order }d).
 \end{aligned}
\tag{11}
$$
Divisibility by $PV$ makes the data independent of the representative of $G$. Within each row of frequencies all but possibly the highest degree vanish, because $M_i$ is evaluation of $(X\,d/dX)^i$. The variable $r$ serves as the index modulo the period. There is no symmetry requirement on $f$. We will impose symmetry on the final grid.

The real moment image of the unit ball is compact and convex by weak-star compactness, since the rows are integrable. We will use separation on this finite list of real and imaginary parts.

**Lemma 3.** A passing trial with $y=n-H\ge N$ gives the sign conclusion of Lemma 1. In §§6–15 we prove this using independent signs or independent choices on one half of the interval. Below we first give the passing trial.

### 5. Putting the odd and binary profiles together

For each odd base use an admissible minimizing profile $S$ at its full power $q$. Solve $PG=S\bmod U_q$ by cyclic divisibility. Multiplication by $P=x^k$ is injective there over the integers and invertible modulo two. Hence the required parity and any required reversal in (10) follow from those of $S$. The constant in time row $qS_{r\bmod q}$ supplies the desired Fourier moments before division by $y$. Its mean is zero.

On the binary component take a reciprocal lift $G$ of $U_n/P$ modulo two in grade $l=n-1-k$, which is even. The quotient has value one at one modulo two. By an even change at the middle monomial arrange $G(-1)=1$. By Lemma 5 below with $g=2$, reduce the remaining binary values without disturbing that one. After Fourier inversion a row for the full power of two, before division by $y$, is
$$
 N h_i+d_i,\quad h_i=(-1)^i,\qquad
 \mathbb E(d_i\mid i\bmod2)=0,\quad |d_i|=O(K^3\sqrt N).
$$
All the classes of $G$ fit together by the integral Chinese remainder theorem.

Now write $S$ for the minimizing profile of norm $M$ at $q=q_p$. By (1) and the polynomial bound $H<K^{10000008}$ we have $y\ge N+M$. On the binary and main odd residues $i,j$ take
$$
                         h_i\big(N+M-2q\max(0,-h_i S_j)\big).
$$
The row means are $Nh_i$, the column means $q S_j$. Each entry has sign $h_i$ and magnitude between $N/2$ and $y$. For each of the two signs choose one column with $-h_i S_j\ge M/(2q)$. In row $i$ add $q d_i$ at that column. The margin there is at least $M$, so the bound and signs are preserved. The column means stay fixed by the parity averages of $d_i$.

Call the adjusted matrix $B_{ij}$. The mean of $y-|B_{ij}|$ is $y-N\ge M$. Add the extra odd row multiplied by $(y-|B_{ij}|)/(y-N)$, using its independent residue. By §2 its magnitude before this multiplication is $o(M)$. Thus the result is in $[-y,y]$ and has the correct mean in every frequency row. Division by $y$ supplies (11) since all required positive degrees are ordinary and the overall mean vanishes. Lemma 3 now yields (1).

### 6. Turning a time gap into a uniform margin

For §§6–15 suppose that
$$
 K/(5R)\le k\le K,\qquad Y\le n\le2^{5k},\qquad
 y\le n-H\quad\text{is a passing trial}.
\tag{12}
$$
Keep (8)–(10) at this $y$ throughout, including when compressing to a larger scale. Denote by $L_i$ the Legendre polynomial orthonormal on $[0,1]$ in degree $i$, positive leading coefficient. The sup norm is at most $\sqrt{2i+1}$ by the Legendre bound (DLMF, references). The first two derivatives have sup norms below $K^8$ for $i\le K$ by Markov's inequality. We measure errors in the rows with $L_i$ in place of $t^i$, always transforming the target by the same linear combination.

**Lemma 4.** There is an $f$ for (11) with $y$ in the right hand side replaced by $n$ and
$$
 |f|\le1-\rho,\qquad \rho=H/(nK^{40}).
\tag{13}
$$

**Proof.** Compress a passing function to the central interval of length $y/n$, putting zero in the two intervals of length $a=(n-y)/(2n)$ at the ends. Call this $w$. Use any real-valued linear combination
$$
 D(t,r)=\sum_\zeta\zeta^r Q_\zeta(t),\qquad \mathbb E |D|=1
$$
of the rows including one, with degrees bounded as in (11). The coefficients are conjugate-consistent. Put $\eta=\mathbb E(|D|-wD)$. If $\eta<a/4$, then
$$
 \tfrac12\le 1-\eta-\eta/a
 \le \mathbb E(wD/t)
 \le \log(1/a)\sum_\zeta |Q_\zeta(0)|.
\tag{14}
$$
For the lower bound the occupied interval has absolute mass at least $1-\eta$ and the loss there after division by $t$ is at most $\eta/a$. For the upper bound replace every polynomial by its constant term. The difference after dividing by $t$ has lower degree and pairs to zero.

On $0\le t\le a$ the mass of $|D|$ is at most $\eta$. By averaging in $r$ against $\zeta^{-r}$, then expanding $Q_\zeta(at)$ in the $L_i$, the sum of absolute values at zero is at most $K^{10}\eta/a$. Indeed each coefficient is bounded by $\sqrt{2K+1}\,\eta/a$ and (9) bounds their number. As $\log(1/a)\le\log(2n)\le 5K$, (14) gives $\eta\ge\rho$. This holds also if $\eta\ge a/4$. Separation in the compact convex moment image of §4 gives (13).

### 7. Adjusting integral data at a prime

The following operations will be used to change $G$ while indicating exactly which rows change. On the cycle of length $q=q_p$ the nonidentity evaluations determine a polynomial modulo $U_q$, and equalities at all of them suffice for equality in this quotient. Polynomials modulo $U_q$ are represented by integer vectors on that cycle up to addition of a common integer. Reversal in any integral grade acts on the cycle by the corresponding permutation.

Use one of these two settings.

* At an omitted prime take every nonidentity frequency of the cycle as adjustable and put $M=p^{\lceil k/(p-1)\rceil}$.
* For $p=2$ take a power of two $g<q_2$ with $b_d=0$ at all binary $d>g$. Use precisely these orders as adjustable and put $M=2^{\lceil k/g\rceil+2R}$.

In either case $P(\zeta)$ divides $M$ in $\mathbb Z[\zeta]$ at every adjustable frequency. In fact $(1-\zeta)^{\phi(d)}$ is associated to $p$, by multiplying $1-\zeta^i$ over the primitive exponents and using the geometric sum in both directions. Factors at distinct bases are units by the cyclotomic resultant formula. For the binary case, at order $d=2^a>g$ each product of distinct lower binary factors divides two, since
$$
 (1-\zeta)\prod_{i=1}^{a-1}\Phi_{2^i}(\zeta)=1-\zeta^{2^{a-1}}=2.
$$
There are at most $2R$ layers of these factors in addition to $(1-X)^k$.

**Lemma 5.** At the adjustable frequencies one may add $2qM C(\zeta)$ to $PG$ for any integral polynomial $C$, leaving all other prime-base components of $G$ unchanged and preserving $G$ itself at every other order on this cycle. This assertion imposes parity but initially ignores reversal. For $4qM C$ one may instead take the average of the change and its signed reversal with sign $(-1)^k$ in grade $n-1$, preserving reversal if present.

**Proof.** Prescribe $M C(\zeta)/P(\zeta)$ at the adjustable frequencies and zero at all others, including one. Inverse Fourier interpolation multiplied by $q$ gives an integral vector since the sums are conjugacy invariant algebraic integers. Twice this vector changes $G$ by an even vector as required. Use the integral Chinese remainder theorem on the distinct prime-base components, also for the half change. In the second assertion the original change to $G$ is divisible by four. Average it with its ordinary reversal in grade $l$. After multiplication by $P$ this gives the signed reversal in the assertion.

In particular, starting with a legal class on this component, one can leave all the adjustable values of $PG$ of magnitude at most $2q^2 M$. To do so prescribe the desired change to zero divided by $4qM$ as evaluations of $C$, zero elsewhere. The inverse vector is real. Round each coefficient to the nearest integer and apply Lemma 5. Each evaluation incurs error at most $q/2$ before rescaling and signed averaging does not increase the maximum. All these targets are degree zero at their respective frequencies. Under uniform measure on the cycle they are realized after normalization by $n$ by a real function of mean zero and sup norm at most $2q^3 M/n$, using Fourier inversion with zero at all other frequencies.

### 8. Local smoothing

Put
$$
 g=\text{least power of two at least }\max(1,2Rk/K),
 \qquad A=2^{k/g}.
$$
Thus $1\le g\le2R$, $2g\le q_2$, $Y^{1/5}\le A\le Y^{1/2}$ and every binary order above $g$ has $b_d=0$. For every omitted prime
$$
 p^{k/(p-1)}\le A/K^{5000000R}.
\tag{15}
$$
Indeed when $g=2R$ we have $k>K/2$ and take the $k/K$ power of the strict opposite of (4). Otherwise $g\le R$ and $k/g-k/(2R)\ge K/(10R)$, which suffices by (2).

The function from Lemma 4 has uniform margin $\rho$. Write
$$
 S(f)=\mathbb E(1-|f|),\qquad m_r=\int_0^1 f(t,r)\,dt .
$$
We will also need a larger **average** margin. A device for obtaining it is to smooth in time on just one residue. On an interval of radius $0<d<1/2$ take the average of the function extended by even reflection at both ends and with period two. This operator $T_d$ is self-adjoint on uniform measure, preserves constants and cannot increase the sup norm. By the first and second derivative bounds of §6,
$$
 \int_0^1 |T_d L_i-L_i| \le K^{10}d^2 .
\tag{16}
$$
Within distance $d$ of the ends use the first derivative, and in the interior use cancellation of the first derivative. Thus on a uniform set of $j_0$ channels the change of a single channel costs at most $K^{10}d^2/j_0$ in every Legendre moment on that product.

On the chosen channel,
$$
 \int_0^1(1-|T_d f(t,r)|)\,dt\ge \tfrac14\min(d,1-|m_r|).
\tag{17}
$$
If the average function has constant sign, the left side equals $1-|m_r|$. Otherwise it has a zero and is $1/d$-Lipschitz. Within distance $d/2$ of the zero its magnitude is at most $1/2$, on a set of length at least $d/2$.

### 9. The binary alternative

**Lemma 6.** Under (12) one may change the binary component of (10), keeping its congruence and any prescribed reversal, and obtain a real function $v$ on the same product with
$$
 |v|\le1-\rho/2,\qquad S(v)\ge A/(32Jn).
\tag{18}
$$
All the Legendre moments of §6 at scale $n$, with the new integral data, have errors at most $J U^{300}/n$.

**Proof.** The binary multiplicity of $U_n/P$ at one is $T-1-k=0$. At primitive order $2g$ the class of $G$ cannot vanish. Such vanishing would force the reduction of $U_n/P$ modulo two to be divisible by $(1-X)^g$ since $\Phi_{2g}\mid V$. Some conjugate of $PG$ there has absolute value at least $A$ by the norm. If any channel has $1-|m_r|\ge A/(4n)$, smooth on it with radius $A/(4n)$. Equations (16)–(17) give the conclusion unchanged in the arithmetic class.

Otherwise every $m_r$ is within $A/(4n)$ of a sign. There are two channels $a,b$ with opposite nearest signs that agree modulo $J/q_2$ and modulo $g$. Indeed if these nearest signs were constant on every such group, they would have zero Fourier coefficient at primitive order $2g$. The original normalized moment would then have magnitude at most $A/(4n)$, a contradiction at the selected conjugate.

Exchange a proportion $\theta$ of the two functions, using $(1-\theta)f_a+\theta f_b$ on $a$ and the complementary mixture on $b$. Choose $\theta\in[1/4,3/4]$ with
$$
 \frac{n\theta}{J}(m_a-m_b)\in4q_2\,2^{\lceil k/g\rceil+2R}\mathbb Z .
\tag{19}
$$
This is possible since $|m_a-m_b|>1$ and the spacing is $O(U^{12}\sqrt Y)$, much smaller than $n/J$. Ordinary moments, all odd-base moments and the binary orders through $g$ are unchanged. At the higher binary orders the change before normalization is the left side of (19) times $X^b-X^a$ evaluated at each root. This is exactly permitted by Lemma 5.

The mixture retains the uniform margin. Its average margin is at least $1/(4J)$. Indeed on the two channels the gain over zero margin is at least $\min(\theta,1-\theta)\int_0^1|f_a-f_b|$, by the triangle inequality applied to the two mixtures. If reflection is prescribed, average the result with $(-1)^k$ times its image under $(t,r)\to(1-t,n-1-r)$ and take the averaged changes in Lemma 5. For moments below a top degree the data are zero. At each top degree the effect is exactly signed polynomial reversal in grade $n-1$ after normalization. The one-site shift between $1-t$ and $(n-1)/n-t$ contributes only lower moments. Both margin bounds persist by convexity. This finishes Lemma 6.

### 10. Restoring the omitted prime powers

Extend the arithmetic class $G$ to a class modulo $V_*$, now with (10) on the full product. For an omitted base $p$ start with the binary-coefficient lift of $U_n/P$ in grade $l$ and use §7 to reduce all the relevant values. Denote by $c_p$ the resulting real function on the cycle of length $q_p$ with those normalized Fourier moments and mean zero. The integral Chinese remainder theorem gives the extension with parity and reversal as required. By (15), (6) and (18),
$$
 \sum_{p\ \mathrm{omitted}}\|c_p\|_\infty
 \le K^{10} A/(n K^{5000000R})\le S(v)/2 .
\tag{20}
$$

The next step makes the time and residue constraints act on the same grid of $n$ sites. All normalized sums on this grid use the factor $1/n$ and argument $t_j=j/n$. We use the rows
$$
 \zeta^j L_i(t_j),\qquad
 \begin{cases}
 0\le i<k& \zeta=1,\\
 0\le i\le b_d &\zeta\text{ primitive of any listed order }d .
 \end{cases}
\tag{21}
$$
The targets are (11) in these coordinates at scale $n$, on the full list and with the new $G$.

Put $l_0=1-|v|$. Convert $v,l_0$ separately to grid vectors. For each progression modulo $J$ split $[0,1]$ into as many equal intervals as it has sites and assign the average on each interval to the corresponding site in increasing order. The total change in residue weights is at most $J/n$ and each time argument moves by at most $3J/n$. Thus the moments at retained frequencies and one change by at most $K^{11}J/n$ and the mean of the second vector is within $J/n$ of $S(v)$. The absolute value of the first vector plus the second is at most one, and the first has magnitude at most $1-\rho/2$.

With both vectors extended by zero off the grid, apply to each the averages
$$
 (A_m z)_j=\frac1m\sum_{d=0}^{m-1}z_{j-dJ}
$$
for $m$ equal to each omitted $q_p$ and each product $q_p q_{p'}$ of two distinct omitted powers. Use the full line until the end. Write $v',l'$ for the two outputs restricted to the grid. Their joint bounds still hold. Put
$$
 w_j=v'_j+\frac{l'_j}{S(v)}\sum_{p\ \mathrm{omitted}} c_p(j\bmod q_p).
\tag{22}
$$
Then $|w_j|\le 1-\rho/4$ by (20).

To bound errors in (22) expand the averages as independent random shifts, of total size at most $K^6 J$. The discarded end sites and replacing every shifted Legendre polynomial by its original value together cost at most $K^{20}J/n$ per row, using (20) for the ratios. All shifts preserve every retained phase and an omitted correction then averages to zero by its own shift. For an omitted frequency, the first term averages to zero. A correction at a different omitted prime also averages to zero, since conditioning on the other shifts leaves a uniform pair of residues by the shift for their product. Uniform individual marginals alone would not ensure this. At its own frequency the correction gives its requested moment times the mean of the initial second vector divided by $S(v)$. The corresponding degree is zero. By (20) the remaining absolute error is at most $J/n$. Thus every error on the full list (21) is at most $J U^{310}/n$.

### 11. Odd integer representatives and an extra moment

We need an odd integer vector matching the targets. First take the binary-coefficient reciprocal lift $B$ of $U_n/P$ modulo two in grade $l$. The class $(G-B)/2$ is integral modulo $V_*$. At the component $U_q$, $q=q_p$, divide it by $V_*/U_q$, a unit there. Use grade
$$
 l'=l-\deg(V_*/U_q)
$$
for this local class. With prescribed reflection it is reciprocal in that grade. All the grades exceed $2Q$ by (6). The class has an integer representative in the indicated grade, reciprocal when required. For the latter assertion, use the cycle description of §7. The permutation $i\to l'-i$ preserves the vector up to a common additive constant, which must be zero by summation. Represent an exchanged pair by two reflected monomials with the specified coefficient. At a fixed position one may do the same for an even coefficient. When $l'$ is even the central monomial can take any integer at its position. This leaves at most one fixed position needing evenness, since for odd $l'$ the permutation has at most one fixed site. Choose the common shift of the cycle entries accordingly.

Multiply back by the respective $V_*/U_q$ and sum, then double and add $B$. The result is a representative $G_0$ in grade $l$. Therefore $H_0=P G_0$ in grade $n-1$ is an odd integer vector, with signed reversal when requested. Its normalized moments agree exactly with the targets of (21). To force exact order we also include $L_k$ at frequency one. We may add $2a P V_*$ to $H_0$ and also its signed reversal, even without a reflection requirement, with any integer $a$. All previous moments are unchanged. The $k$th ordinary moment in raw units changes, up to sign, by $a$ times
$$
 D_k=4k!\,V_*(1)\prod_{d=p^i\le Q}p^{b_d}.
\tag{23}
$$
Indeed $P$ has order $k$, and the signed reversal in grade $n-1$ contributes the same amount at that order. Before choosing $a$, correct the earlier rows of $w$ in (22) exactly, as explained in §12. Choose $a$ to make the new raw moment nonzero and within $D_k$ of the raw moment of the corrected real vector. This is possible on any translate of the arithmetic progression, by using an adjacent value if needed.

Continue to denote the adjusted integer vector by $H_0$. Since the lower degrees agree exactly, the discrepancy in the additional row is at most
$$
 \sqrt{2k+1}\,4^k D_k/n^{k+1}< n^{-2}.
\tag{24}
$$
Here the leading coefficient of $L_k$ is $\sqrt{2k+1}\binom{2k}k$. We give the estimate next.

### 12. Real correction on the grid

We first detail the numerical estimate in (24). Only the retained bases enter the extra product. Thus
$$
 \log \prod_{d=p^i\le Q}p^{b_d}
 \le 2R\log J\le 6000000 R^2\log K .
$$
This is at most $K$ under (2). Also $\log V_*(1)\le 16K$. Now $\log n\ge10^{16}R\log K$ and $k\ge K/(5R)$ suffice. In particular we use the shorter product bound here when $R$ grows.

For all rows in (21) with the additional row if desired, the normalized Hermitian Gram matrix differs from the identity by at most $K^{15}/n$ per entry. At equal frequencies use a Riemann sum and the derivative bounds in §6. At different frequencies use summation by parts since the argument fractions have distinct denominators or numerators and separation at least $1/Q^2$ modulo one. The list has at most $K^5$ rows, so the inverse has norm at most two. Thus conjugate-consistent errors of size at most $\epsilon$ in the normalized moments can be corrected by adding a real vector of sup norm at most $K^{15}\epsilon$. Use a linear combination of the conjugate rows and take real parts.

Apply this first on (21) with error $J U^{310}/n$. Choose the additional integer moment of §11 using the corrected real vector. Apply the estimate again with the extra row and (24), keeping all other rows fixed. Signed reversal averaging of the real vector when prescribed preserves every equality, by closure of these lists under reversal and the symmetry of $H_0$. Write $w^*$ for the final real vector. By (5), (13) and (22) it satisfies
$$
 |w^*_j|\le 1-2\delta,\qquad \delta=U^{10^6}/n .
\tag{25}
$$
It agrees with the odd integer vector $H_0$ in all sums on the expanded list. Only the ordinary sums will have to be prescribed on the final signs.

### 13. From means to signs

Include all ordinary degrees $0,\ldots,k$ in an integer column $v_j=(1,j,\ldots,j^k)$. For reflection with sign $\sigma=(-1)^k$ use only $j<n/2$ and replace each column by $v_j+\sigma v_{n-1-j}$. Use independent bits with expectations $p_j=(1+w^*_j)/2$ on the resulting index set, and integer targets $x_j=(1+H_{0,j})/2$. We seek equality between the sum of the columns weighted by these bits and by $x_j$. This gives the required ordinary moments for the signs twice the bits minus one, including on unfolding by $\sigma$.

Put
$$
 L=\lceil\log_2 n\rceil,\qquad
 F_0=2^{(k+3)(L+2)},\qquad C=1+(k+1)\log_2 F_0 .
\tag{26}
$$
Under (12), $C\le K^5$. Congruence modulo $F_0$ suffices for equality since the target sum equals the expectation and the sum of absolute entries in any row is below $F_0$.

For a vector $\alpha$ modulo $F_0$ in every coordinate, reduce $u_j=\langle\alpha,v_j\rangle/F_0$ to $[-1/2,1/2)$. Say the row is close if $\sum u_j^2\le 2C/\delta$. We show below that on every such row
$$
 \max|u_j|\le U^{-400000},\qquad
 \sum_j u_j(w^*_j-H_{0,j})=0 .
\tag{27}
$$
By character orthogonality the success probability is the average over $\alpha$ of
$$
 \exp(-2\pi\mathrm i\sum_j x_j u_j)
 \prod_j(1-p_j+p_j\exp(2\pi\mathrm i u_j)).
$$
The absolute value is at most $\exp(-8V_0)$ where $V_0=\sum_j p_j(1-p_j)u_j^2$, by squaring each factor and bounding the sine by its chord. The sum of magnitudes at $V_0>C$ is less than $1/2$ before averaging. Otherwise (25) gives closeness. By (27) center each bit inside the expectation. Each centered factor has real part at least $3/4$, and imaginary part bounded in magnitude by $(7^3/6)p_j(1-p_j)|u_j|^3$ by the cubic error in the sine. Thus the sum of absolute arguments is at most $80C U^{-400000}<\pi/2$. These products have nonnegative real parts, with one at the zero row. The probability exceeds $2^{-C}$.

On the unrestricted grid the probability of either specified reflection is at most $(1-2\delta(1-\delta))^{n/2}$ by independent pairs. Its double is below $2^{-C}$. Thus even excluding both symmetries leaves a solution. In the folded case use the prescribed symmetry throughout. The nonzero ordinary moment in degree $k$ guarantees exact order in each case.

### 14. What a close row can contain

On the entire grid extend the folded formula if necessary, reducing independently to the same centered interval. Then
$$
 u_j=B(j)+g_j,\qquad \deg B\le k,\qquad
 g_j\in\mathbb Z,\qquad \sum_{j<n}u_j^2\le4C/\delta .
$$
Here $B$ is a real polynomial. Let $D=K^6$. There is an integer polynomial $C_0$ with coefficients $0,\pm1$, unit ends, degree at most $D$ and divisible by $(1-X)^{k+1}$. Compare subsets of $0,\ldots,D$ by the integer sums in degrees through $k$. The log of the number of lists is $O(K^2\log D)=o(D)$, so take a difference and remove initial zeros.

At any site $j$ apply this stencil at every stride up to $\lfloor(n-1)/(2D)\rfloor$ in the longer direction. The result is integral since these differences kill $B$. The distance of $u_j$ from the nearest integer is $|u_j|$, bounded by the sum of the other absolute values in any such stencil. Square by Cauchy's inequality and sum over strides. Each other site is used at most $D$ times. Thus
$$
 \|u\|_\infty^2\ll \frac{D^3}{n}\sum_{j<n}u_j^2
       \ll K^{23}/U^{10^6}.
\tag{28}
$$
This gives the first bound of (27), excludes ties and makes all integral stencil values zero at any stride fitting in the grid.

With $S$ the forward shift, extend $u$ to the integers by $C_0(S)u=0$. Each $C_0(S^b)u$ for $1\le b\le D+1$ satisfies this recurrence and vanishes on at least $D$ consecutive sites, so vanishes identically. Any common root $z$ of the $C_0(X^b)$ is nonzero and repeats a power among its first $D+1$ powers. Its order is at most $D$. Taking the polynomial greatest common divisor and subtracting $B$ gives
$$
 g_j=\sum_{d\le D}\ \sum_{\zeta\ \mathrm{primitive\ of\ order}\ d}
          \zeta^j P_\zeta(j).
\tag{29}
$$
The extension of $g$ is integral by the unit ends. Equation (29) uses the basis of polynomial multiples of the roots raised to $j$, with degrees less than the root multiplicities, by confluent interpolation. Its coefficients lie in the common cyclotomic field by the unique linear system. The polynomials at conjugate roots have the same degree.

Let $a_d$ be that degree plus one, zero at missing orders. Raise $a_1$ to at least $k+1$ to allow $B$. All $a_d\le D$. For $d>1$ with $a_d>0$ or for $a_1>k+1$, put $h=a_d-1$. Let $\beta_\zeta$ be $h!$ times the leading coefficient of $P_\zeta$. It belongs to $\mathbb Q(\zeta)$ by invariance under the automorphisms fixing $\zeta$. At this degree it is unchanged in the expansion of $u$.

For each $1\le e\le D$ average the shifts indexed by $0\le b<de$ with weights $\zeta^{-b}/(de)$, repeating each average $D$ times. At any different frequency of order $e$ this reduces polynomial degree until the term disappears. At the selected frequency it preserves the leading coefficient. The averages cost $O(D^4)$ sites and never increase the maximum modulus. Demodulate by $\zeta^{-j}$ and now take the $h$th forward difference at stride $\lfloor n/(2h)\rfloor$ for $h>0$. For $h=0$ read the constant. At every conjugate,
$$
 |\beta_\zeta|\le(6\max(1,h)/n)^h\|u\|_\infty .
$$
Conversely apply the polynomial in $S$ given by deleting one factor $X-\zeta$ from $\prod_e\Phi_e^{a_e}$ to $g$ at zero, using $\Phi_1=X-1$. This gives the nonzero algebraic integer
$$
 \zeta^h\beta_\zeta\Phi'_d(\zeta)^{a_d}
          \prod_{e\ne d}\Phi_e(\zeta)^{a_e}.
\tag{30}
$$
Indeed $(S-\zeta)^h$ on the surviving term gives the factorial and the factor $\zeta^h$.

### 15. Trimming to the prescribed list

Write $M=\log n$ and $v_d=\phi(d)a_d$. Call two different orders neighbors if their ratio in one direction is a positive integral power of a prime $p$. Give a neighbor $e$ of $d$ weight $w_{de}=\log p$ for smaller $e$, and $w_{de}=\phi(d)\log p/\phi(e)$ for larger $e$. The derivative in (30) divides $d\zeta^{d-1}$ in the algebraic integers. The absolute norm of $\Phi_e(\zeta)$ is one off these neighbors and $p^{\phi(\min(d,e))}$ on them by the cyclotomic resultant formula. Taking norms in (30), with $\log(6\max(1,h)d)\le14\log K$, gives
$$
 (a_d-1)M+400000\log U\le
 14 a_d\log K+\phi(d)^{-1}\sum_{e\sim d}w_{de}v_e .
\tag{31}
$$
This holds at every positive entry except possibly $d=1$ with $a_1=k+1$. The row sum of weights is at most $5\log D=30\log K$. Smaller neighbors cost at most $\log d$. For the others sum $2\log p/p^i$ through $p^i\le D$ and use $\lfloor D/p^i\rfloor\ge D/(2p^i)$ in $\log(D!)$.

The maximum $v_d$ must occur at that exception. Otherwise (31) would give $(a_d-1)M+400000\log U\le44a_d\log K$, impossible by (2). Thus $a_1=k+1$ and $v_d\le k+1$ for every $d$. For $d>1$ put $z_d=\phi(d)\max(a_d-1,0)$. When $z_d>0$, multiply (31) by $\phi(d)$ and absorb $14v_d\log K$ using $v_d\le 2z_d$. The row sum first gives
$$
 z_d\le 60(k+1)(\log K)/M\le 200R\log K .
$$

We sharpen this bound to avoid paying a factor $K^{O(R)}$ on top of $J$ at fixed $R$. In the neighbor sum after multiplication, terms from all the $z_e$ cost at most $6000R(\log K)^2=o(K)$ by (2). Of the remaining single copies of $\phi(e)$ at active $e>1$, smaller neighbors cost at most $\phi(d)\log d\le z_d\log d$. Larger neighbors $e=dp^i$ have $p^i\le2(k+1)/\phi(d)$ and each costs $\phi(d)\log p$. Thus (7) bounds their total by $8(k+1)$. The contribution at one, when present, is $(k+1)\log p$ for a prime power $d=p^a$. Absorb the smaller neighbor bound and $14v_d\log K$ on the left. Uniformly this proves
$$
 z_d\le 40R(1+\log d)\qquad (d>1).
\tag{32}
$$
In (31), the smaller neighbors other than one now contribute at most
$$
 \log d+40R(1+\log d)\log d/\phi(d)
 \le 6\log K+1000R ,
$$
using $\phi(d)\ge\sqrt{d/2}$ by the prime factor product. Also $a_d\le1+100R$ for $d>1$.

If a positive entry has an order with two different prime divisors, take the largest such order. It has no active larger neighbor and no neighbor one. Equation (31) is impossible by the last bound, absorbing $14(a_d-1)\log K$ into the left side. Thus only prime powers remain outside one. For each such $d=p^a$, larger neighbors now cost at most
$$
 \log D+40R\sum_{i\ge1}\frac{(1+\log(dp^i))\log p}{p^i\phi(d)}
 \le 6\log K+2000R
$$
in (31), by the geometric series and its derivative. Moreover $d\le 2(k+1)\le Q$.

For a remaining positive entry return to the inequality preceding (31). We keep the exact coefficient $M$. The derivative and stride bounds there cost
$$
 a_d\log d+h\log(6\max(1,h))
 \le 6\log K+1000R+\log(h!)+300R
$$
by (32) and $h!\ge(h/\mathrm e)^h$ for $h>0$, with $h\le100R$. Thus the factorial in (8) has a second use. With the neighbor bounds and $\log U=\log K+R\log 2$ we get
$$
 hM-\log(h!)+1000\log K\le k\log p/\phi(d).
\tag{33}
$$
This includes the cost $\log p/\phi(d)\le\log 2$ of the extra ordinary degree in $a_1$. Here $h\le k$ by the bound on $v_d$. Equation (33) implies $y^h/h!<p^{k/\phi(d)}$, hence $h\le b_d$.

We have proved that $u$ on the grid belongs to the span of (21) with the added ordinary degree $k$. Equation (27) follows from §12. In the folded case use the full sum and divide by two, since absence of ties gives $u_{n-1-j}=(-1)^k u_j$. This completes the proof of Lemma 3 under (12), which applies to §5.

## Part B. The exact cutoff at multiples of fifteen

### 1. Statement

A Littlewood polynomial of length $n$ has coefficients $f_i=\pm1$ in positions $0\le i<n$ and zero elsewhere. Its order at one is at least $K$ when
$$
 \sum_{i=0}^{n-1}f_i i^j=0\qquad (0\le j<K),
\tag{1}
$$
using $0^0=1$. Indeed the first $K$ Taylor coefficients at one give the equivalent binomial moments. Reflection means $f_{n-1-i}=\sigma f_i$ with a common sign $\sigma$. At exact order $K$, comparing leading terms under reversal forces $\sigma=(-1)^K$.

Throughout let
$$
 T=2^v,\qquad K=T-1,\qquad n=Tb,\qquad b\text{ odd and positive}.
$$
Order at least $K$ here implies exact order $K$. Write $U_j(X)=1+X+\cdots+X^{j-1}$. Modulo two the polynomial is $U_n=(1-X)^K U_b(X^T)$, with the last factor nonzero at one. Thus $K$ is the binary upper bound.

Put
$$
 B(T)=\sum_{u\mid T/2}u\,2^{T/u-1},\qquad
 (h_0,h_1,h_2,h_3)=(9,7,6,13).
\tag{2}
$$

**Theorem 1.** For all sufficiently large $v$ the following assertions hold.

* If $15\mid n$, a word satisfying (1) exists if and only if $n\ge B(T)$. When it exists one may require negative reflection or forbid both reflections.
* Among all odd multiples of $T$ the least length satisfying (1) is
$$
 n_*(T)=B(T)+2T h_{v\bmod4}.
\tag{3}
$$
The minimum is the same under either symmetry choice above.

This is a fixed binary valuation. The minimum over all binary valuations is a different problem. We give no effective first exponent for the theorem. For example $B(16)=33072$ and (3) gives 33360. Existence at this small instance does not follow.

The equal-moment formulation and symmetry questions are discussed by Buhler, Golan, Pratt and Wagon. In Equipow, Astra gives the lower bound 33360 at order fifteen among odd multiples of sixteen, and studies a search for the few changes to the alternating word. That example motivated this calculation. Here the allowance above $B(T)$ is zero. We give the proof in full. It uses binary interpolation and the Fourier argument for small moments as in Part A.

### 2. Necessity and the first length

Write $x=1-X$ and let $F=x^K G$ be a passing polynomial. On the cycle of size $m$ its profile is its reduction modulo $X^m-1$, that is, the vector of sums in the classes modulo $m$. Modulo two, $G(1)$ is odd by §1.

For $u\mid T/2$ let $\zeta$ have order $2u$. In $\mathbb Z[\zeta]$, $(1-\zeta)^u$ is associated to two. This follows by taking the product over odd exponents, since geometric sums and the inverse exponents show that each $1-\zeta^a$ in the product is associated to $1-\zeta$. Put $C_u=2^{T/u-1}$. In the ring modulo two, written as $\mathbb F_2[X]/x^u$, we therefore have
$$
 F(\zeta)/C_u\equiv x^{u-1}=U_u .
\tag{4}
$$
Indeed the remaining unit and $G$ have constant term one in $x$. In the power basis through degree $u-1$ the original coefficients of $F(\zeta)$ are the differences of opposite entries at size $2u$. All these differences are odd multiples of $C_u$.

If the peak absolute sum at size $u$ is $b_u$, splitting the corresponding class gives $2b_{2u}\ge b_u+C_u$. Start with $b_1=0$. Iteration yields $Tb_T\ge B(T)$, proving $n\ge B(T)$.

Now
$$
 B(T)/T=\sum_{s=2,4,\ldots,T} 2^{s-1}/s
$$
is odd, the indices being powers of two. Modulo three, $B(T)\equiv-(T-1)$, and modulo five, $B(T)\equiv3(T/2-1)+T\equiv2$ for $T\ge4$. Hence the first $n\ge B(T)$ in our valuation class with $15\mid n$ is precisely (3), by reducing the multiplier of $2T$ modulo fifteen.

If $B(T)\le n<n_*(T)$, then for large $T$ we have $n<3\cdot2^K$. Thus (4) at $u=1$ gives $|F(-1)|=2^K$. Up to global negation the word differs from $(-1)^i$ in $(n-2^K)/2$ positions. At some $p\in\{3,5\}$ not dividing $n$, at least one class sum at $p$ is odd. All the sums are divisible by
$$
 p^{\lfloor(K-1)/(p-1)\rfloor}.
\tag{5}
$$
To see this, evaluate at a primitive $p$th root $\omega$. As before, $(1-\omega)^{p-1}$ is associated to $p$. Divide the value of $F$ by (5), leaving a multiple of $1-\omega$. Such an element has a unique sum-zero integer representative on the $p$-cycle. Existence follows by multiplying a representative by $1-X$, and uniqueness by the only relation $U_p(\omega)=0$ up to scalar. This proves the divisibility. Since each alternating class sum has magnitude at most one, the sum of absolute values over the classes is at most
$$
 n-2^K+p=O(T2^{T/2}),
$$
smaller than (5) for both primes. This proves the remaining lower bound.

### 3. A binary profile with a compatible lift

Assume henceforth $15\mid n$ and $n\ge B(T)$. Put
$$
 h=(n-B(T))/(2T)\ge6 .
$$
We will use finite Laurent polynomials. Reversal in grade $l$ takes $A(X)$ to $X^l A(1/X)$. Call a lift an integer Laurent polynomial $H$ such that
$$
 x^K\mid H,\qquad H\equiv U_n\pmod2,\qquad H(X)=-X^{n-1}H(1/X).
\tag{6}
$$
The positions of $H$ may extend beyond the interval of the word. The congruence requires even coefficients there.

First prescribe at every size $2u$ in (4) the common opposite difference $\sigma_u C_u$, where $\sigma_u=1$ except for $\sigma_{T/2}=-1$. We assume $T\ge4$. We recall how to achieve these differences by a single multiplier $G$ on the $T$-cycle with
$$
 G\equiv1\pmod2,\qquad G(X)=G(1/X)\pmod{X^T-1}.
\tag{7}
$$
At $\zeta$ of order $2u$ take the value
$$
 G_u=\sigma_u\left((1-\zeta)^u/2\right)^{-T/u}.
\tag{8}
$$
It is real and an algebraic integer. Since $U_u(\zeta)=2/(1-\zeta)$, its product with $(1-\zeta)^K$ gives the desired value.

Write $2^a=T/u$. Then $G_u\equiv1\bmod 2^{a+1}$. For $u=1$ this is direct. Otherwise in $(1-\zeta)^u$ the ends cancel, the middle coefficient has valuation one and every other coefficient has valuation at least two by $v_2\binom ui=v_2(u)-v_2(i)$ for $0<i<u$. The unit in parentheses in (8) thus agrees modulo two with $\zeta^{u/2}$. Repeated squaring increases the precision by one bit at each step. The power of $\zeta^{u/2}$ thus obtained is the prescribed sign, proving the congruence.

Represent $G_u-1$ in the power basis through degree $u-1$ by $A_u(X)$. Then
$$
 G=1+\sum_{u\mid T/2}\frac uT A_u(X)
             \sum_{j=0}^{T/u-1}(-1)^jX^{ju}.
\tag{9}
$$
The corrections have even integer coefficients. Each inner sum is supported in evaluation on the roots of order $2u$ among the $T$th roots, where it equals $T/u$. Reality at all these roots gives (7).

Put $S=x^K G$ on the $T$-cycle. To get (6), start with $U_b(X^T)$, of reversal grade $n-T$. On the cycle subtract its projection $b$ at zero from $G$, divide by two, then subtract a common integer to make the entry at $T/2$ zero. Call the resulting reciprocal correction $R$. Write $m=(n-T)/2$, a multiple of $T$. Then take
$$
 H=x^K\left(U_b(X^T)+2\sum_{-T/2<j<T/2}R_{j\bmod T}X^{m+j}\right).
\tag{10}
$$
This includes $R_0$ at $m$. Subtracting the common integer made no change after multiplication by $x^K$ on the cycle. Thus $H$ has profile $S$ and is a lift.

### 4. Where the small counts occur

For an index $i$ modulo $T$ write $\varepsilon_u(i)=(-1)^{\lfloor i/u\rfloor}$. Splitting each parent with the prescribed differences gives
$$
 S_i=\frac1T\sum_{u\mid T/2} u\,\sigma_u C_u\,\varepsilon_u(i).
$$
The first term dominates the others combined for large $T$. Thus $S_i$ has sign $(-1)^i$. The required number of changes to that alternating sign in the class, called the flip count, is exactly
$$
 \frac{b-(-1)^iS_i}{2}
   =h+\sum_{\substack{u\mid T/2\\\sigma_u\varepsilon_u(i)\ne(-1)^i}}
           \frac{2^{T/u-1}}{T/u}.
\tag{11}
$$
The opposite count is at least $b/2$. In particular these data fit at every $n$ under consideration.

Take
$$
 t=2^{\lfloor v/3\rfloor},\qquad d=T/t,\qquad Y=X^d,\qquad m=n/d .
\tag{12}
$$
From now on $m$ denotes this progression length. We use $t\asymp K^{1/3}$ and $d\asymp K^{2/3}$. The progressions $i=r+dj$, $0\le j<m$, have $0\le r<d$. Reversal exchanges $r$ with $d-1-r$.

If $h\le2^{3t/2}$, call the progressions $0,d-1$ frozen. Otherwise none are frozen. Call all the others active. The following consequences of (11) explain this choice.

* In a frozen progression the terms with $u<d$ all agree with alternation. Each of its $t$ classes modulo $T$ has at most $h+2^t$ flips, and at most one has exactly $h$. Indeed agreement at all remaining bits fixes those bits uniquely.
* Otherwise, when $r\ne0,d-1$, some term with $u\le d/2$ disagrees, so each count is at least $h+2^{2t-1}/(2t)$. If all progressions are active we can always use the lower bound $h$.
* For $r=1,d-2$ the term $u=2$ disagrees, giving counts at least $h+2^{T/2}/T$.

The proof will realize the frozen entries exactly and use the active ones to correct moments. The last pair can absorb the cost of the odd prime powers.

### 5. The missing classes in an integral Taylor ring

Let $L=K-1=T-2$, and write
$$
 \Lambda=\mathbb Z[X,X^{-1}]/x^L,\qquad
 Q=\langle X^i : i\bmod d\text{ active}\rangle_{\mathbb Z},
 \qquad D=\Lambda/Q.
\tag{13}
$$
In (13), $Q$ is an additive subgroup of $\Lambda$, stable under $Y$ and $Y^{-1}$. These two units act on $D$. Write $D_0$ for the subgroup of $D$ generated by all powers of $Y$, meaning their images as elements of $\Lambda$. The distinction between elements of $D$ and operators on $D$ will be useful.

**Lemma 2.** $D$ is a finite 2-group with
$$
 \dim_{\mathbb F_2}D/2D\le2t,\qquad 2^A D=0,
 \qquad A=(2t+6)\lceil\log_2(2T)\rceil .
\tag{14}
$$

**Proof.** In the basis $(X-1)^j$, $0\le j<L$, the column of $X^i$ is $(\binom ij)_j$. The determinant of the columns on $L$ consecutive terms of one progression of step $d$ is $d^{L(L-1)/2}$ up to sign, by the Vandermonde determinant and the leading coefficients $1/j!$. Thus $D$ is finite of 2-power order. The first $L$ powers of $X$ are a basis and at most $2t$ of them are outside the active progressions. This proves the dimension bound.

Take the first $L$ nonnegative active indices, a set $I$ in $[0,M]$, $M=\max I$. Then $M<T+4t$ for large $T$, since in this initial segment at most $2t+2$ points are omitted for $4t<d$. The column at any missing $j\in[0,L-1]$ is the interpolation combination with coefficients
$$
 \prod_{b\in I,\ b\ne i} \frac{j-b}{i-b},\qquad i\in I .
$$
For the numerator start from $j!(M-j)!$ in absolute value, deleting at most $2t+3$ nonzero factors, each of valuation at most $\log_2 M$. The denominator divides $i!(M-i)!$, which divides $M!$. The remaining loss in valuation is at most $v_2\binom Mj\le\lfloor\log_2 M\rfloor$ by the factorial formula. Thus multiplying by $2^A$ leaves only odd denominators. They can be removed in the 2-group. This proves (14).

**Lemma 3.** For $u$ a power of two at least $4T$,
$$
 (1+X^u)/2
\tag{15}
$$
acts as an integral automorphism on $Q$. On $\Lambda$ it does so for every binary $u\ge T$.

**Proof.** On $\Lambda/2\Lambda$ we have $X^T=1$, so $(Y-1)^t=0$. On $Q/2Q$ the kernel of reduction into $\Lambda/2\Lambda$ has dimension at most $2t$. Indeed $Q$ has rank $L$, and the cokernel has dimension given by (14). The operator $Y-1$ is nilpotent already on $\Lambda$ and hence also on the kernel. Consequently $(Y-1)^{3t}=0$ on $Q/2Q$. Raising to the power $4t$ gives $Y^{4t}=1$ there. This proves integrality in both cases. Over the rationals (15) is unipotent, so its determinant is one, proving the lemma.

### 6. Splitting a binary class

Suppose first that we can change all positions in a lift. At size $u\ge T$, a power of two, fix a class $i$ and use (15) on $\Lambda$. There is an integral Laurent polynomial $J$ with
$$
 2X^i-(1+X^u)J\equiv0\pmod{x^L}.
$$
Therefore
$$
 2(1-X^u)\left(2X^i-(1+X^u)J\right)
\tag{16}
$$
has even coefficients, is divisible by $x^K$ and changes the profile at $2u$ by $4$ at $i$ and $-4$ at $i+u$. Subtract the reverse in grade $n-1$ to pair with the other class. No class at even $u$ is fixed by this reversal. This preserves (6). The same construction for $u\ge4T$ and active $i$ uses $Q$ instead. We then choose $J$ supported on active indices, keeping every actual coefficient on the frozen progressions unchanged.

Counts are always measured relative to $(-1)^i$. For a parent with flip count $f$ the two child counts sum to $f$, and (16) changes one by two and the other by minus two. Both are integers for the initial lift by parity, though they might be outside their capacities. Choose the most balanced split with the given parity. The two counts differ by at most two.

Use this rule on the full grid at $u=T,2T$. From $f\ge6$ the first children have at least two flips. From $f\ge7$ they have at least three, and if $f=6$ at most one child can have just two. At the second split all counts are nonnegative, with at most one zero descendant for $f=6$ and none otherwise. Capacities at each level differ between siblings by at most one. The opposite counts are ample, by $b/2$ at the start and the near-balanced splits. In particular, if the progression at zero is frozen, at least $4t-1$ of its $4t$ classes at size $4T$ have a positive count.

### 7. Moving a small number of flips

The next step bridges the difference between prescribing residue sums and prescribing actual signs.

**Lemma 4.** After the first two splits there is a lift with the same profile at $4T$ which on the frozen progressions agrees with actual signs in the length interval and is zero outside it.

**Proof.** We need only consider the case of two frozen progressions. Start with the one at zero. Put signs on it with the specified counts at $4T$, initially placing one reserved flip at the first site $db$ of each of $2t$ consecutive occupied labels $b$ in $[0,4t-1]$. These labels exist even if one is empty. Here $b$ is a local label. Put all other flips at the far ends of their classes. We may move each reserved flip by $4T$ times any integer from 0 to $2^A-1$. There is room, since $A=O(t\log K)=o(K)$, the total number of flips here is at most $t(2^{3t/2}+2^t)$, and each class has at least $\lfloor 2^K/(4T)\rfloor$ sites.

Write $P$ for the signs on this progression alone with zero elsewhere and $H_0$ for the part of the current lift on it, including any terms outside the interval. Then
$$
 W=\frac{P-H_0}{2(1-X^{4T})}
\tag{17}
$$
is integral Laurent in $Y$ by parity and the class sums. We want its image in $D_0$ to vanish.

The dimension of $D_0/2D_0$ is at most $2t$. Indeed for a finite abelian 2-group the dimension modulo doubling equals the dimension of the subgroup killed by two, by counting, and these subgroups respect inclusion. On $D_0/2D_0$ the nilpotent $Y-1$ therefore has index at most $2t$. In particular $Y^{2t}=1$ on that space. The $2t$ consecutive labels give a spanning set there because the powers of $Y$ generate $D_0$. With $Z=Y^{4t}=X^{4T}$ we have
$$
 (Z-1)D_0\subseteq4D_0 .
\tag{18}
$$
Indeed $Y^{2t}-1$ sends $D_0$ into $2D_0$, and we square the operator $Y^{2t}$.

At bit $a$ of a move, a flip now at $db+4Tj$ may advance by $4T\,2^a$. At these positions the alternating sign is positive. Its change to (17) is
$$
 Y^b Z^j U_{2^a}(Z)\equiv 2^aY^b
                         \pmod{2^{a+1}D_0}.
\tag{19}
$$
In the group notation the polynomial on the left acts on the image of 1. For (19), expand $U_{2^a}(Z)$ as the product of $1+Z^{2^l}$ over $0\le l<a$. Each factor is twice the identity plus a map into $4D_0$ by (18), giving the congruence by induction. Since the shifted generators span modulo two, if the discrepancy is in $2^aD_0$ we can put it in $2^{a+1}D_0$ by a subset of the moves. After $A$ bits it is zero.

By definition of $D$, take an integral Laurent polynomial $J$ on active positions with $W\equiv J\bmod x^L$. Add $2(1-X^{4T})(W-J)$ to the lift and subtract its reverse in grade $n-1$. This preserves (6) and the profile at $4T$. It installs $P$ exactly and the desired signs on its mate. This proves the lemma.

### 8. Completing the binary profiles

Let $q_p$ be the largest power of $p$ not exceeding $2K$, for primes $p\le 2K$. We use these moduli on the decimated index $j$ in (12), separately on each active progression. At two, $q_2=T$, so the full period required for this step is $dT$. From size $4T$ to $dT$ use (16) on the active classes alone. For any child several levels below a class at $T$ its flip count differs from the original count divided by the number of descendants by at most two, by geometric summation. The same estimate with four in place of two holds for the opposite count.

In particular, writing $H$ again for the resulting lift and $A_r=\sum_j H_{r+dj}$, we have
$$
 |A_r|\le m .
$$
On every active class modulo $dT$ the smaller of the two sign counts is at least
$$
 (h+2^{3t/2})/K^C,
\tag{20}
$$
where $C$ is an absolute constant, and on $r=1,d-2$ the same assertion holds with $2^{T/2}$ in place of $2^{3t/2}$. When there are frozen progressions the active bound (20) also holds with $2^{2t}$ in place of $2^{3t/2}$. Indeed apply §4, considering separately whether $h>2^{3t/2}$. The factor $K^C$ absorbs $d$, $T$ and absolute constants. Below such powers can increase at successive occurrences.

### 9. Small profiles at the odd primes

For each odd $p\le2K$ we need a profile $S^{(p)}$ on $q=q_p$ such that
$$
 \begin{gathered}
 S^{(p)}\equiv x^K G_p\pmod{X^q-1},\qquad
 S^{(p)}_i\equiv N_i(q)\pmod2,\\
 S^{(p)}_{n-1-i}=-S^{(p)}_i,\qquad
 \max_i |S^{(p)}_i|\le K^C 7^{K/6},\\
 N_i(q)=\#\{0\le j<n:j\equiv i\bmod q\}.
 \end{gathered}
\tag{21}
$$

Here $G_p$ is integral.

At three and five start at size $p$ with the zero vector, since $p\mid n$ and the counts there are even. For all other odd primes start at size one with zero. Given a profile at a power $a$ of $p$ smaller than $q$, lift by any representative of its quotient by $x^K$ to get a multiple $V$ at $pa$. Within any parent we may transfer between children in steps of
$$
 E=p^{\lceil(K-1)/((p-1)a)\rceil}.
\tag{22}
$$
Indeed at a primitive $pa$th root $\zeta$, $(1-\zeta)^{(p-1)a}$ is associated to $p$, as in §2. Lift $E/(1-\zeta)^{K-1}$ by an integer polynomial and multiply by $U_a$. After multiplication by $x^K$ this agrees with $E(1-X^a)$ at every primitive root and at all lower orders, proving the transfer rule.

Write $V'$ for the negative reverse. With the prescribed parity choose each child value $s_i$ so that $2s_i\equiv V_i+V'_i\bmod E$, and within $E$ of its parental average. Use the parent sum to set the last child, pairing exchanged parents by negative reversal. In the fixed parent use paired choices and take the fixed child last. Its sum must be zero and its parity is even since the total count in this parent is even. The last congruence follows by summation. The vector doubled is a cyclic multiple by (22) applied to $V+V'$. It follows that the vector itself is a multiple. In fact $x$ maps integer cycles of size $pa$ onto the zero-sum cycles and its restriction to those has determinant of absolute value $pa$ by evaluation on the nonidentity roots. The index of multiples of $x^K$ in the zero-sum cycles is therefore odd.

The extra error in each child is at most $pE$. At the first step for $p=3,5$ the exponential parts of (22) are bounded by $3^{K/6}$ and $5^{K/20}$. For $p\ge7$ use the decrease of $\log p/(p-1)$. Later steps only reduce the exponent. The polynomial factor covers all levels and rounding, proving (21). The strict comparison
$$
 7^{1/6}<2^{1/2}
\tag{23}
$$
is essential for using these data on the pair chosen in §4.

### 10. Assigning the odd profiles to progressions

The lift already agrees with signs on any frozen positions. On active $r$ assign integer totals $J_{r,a}$, one for each $j\bmod q=a$ in progression $r$, with the parity of the number of such sites, sum $A_r$, and the required negative reversal across progressions. They are to give, together with the frozen signs, precisely (21) in the original coordinate $i=r+dj\bmod q$.

First round near $A_r/q$ with the prescribed parity, using the last slot for the sum and reflecting the choices. Each entry differs from this average by $O(q)$. Since $d$ is a unit modulo $q$, every progression supplies one entry at each original residue. Its contribution has that average plus the stated error. On frozen progressions the actual signs have a similar property with error at most $O(1+t(2^{3t/2}+2^t))$ by §4, first using the baseline sign. The sum of the $A_r$ over all progressions including the frozen ones is zero. Hence the discrepancy left from (21) is a negatively reflected vector of even integers of magnitude at most $K^C7^{K/6}$.

Assign this discrepancy on $r=1,d-2$. In the original labels, for each exchanged pair of residues add the discrepancy at one of them to that entry on $r=1$. Subtract the same amount at the reversal-fixed residue to keep the sum unchanged. Impose negative reversal on $r=d-2$. The changes at the fixed residue cancel globally. This gives
$$
 |J_{r,a}-A_r/q|\le
 \begin{cases}
 K^C 7^{K/6},&r=1,d-2,\\
 K^C,&\text{otherwise}.
 \end{cases}
\tag{24}
$$
We now show that these simultaneous counts are compatible with an integer lift, a stronger requirement than real moment matching.

### 11. Changing one odd modulus

**Lemma 5.** Suppose a lift satisfying (6) agrees with the frozen signs. At one odd $q=q_p$, the active totals can be changed to those in §10 while preserving the frozen signs, (6), and all progression totals at the other moduli $q_{p'}$ including the binary one.

**Proof.** Set $u=d\prod_{p'\ne p} q_{p'}$. The step $u$ is prime to $q$ and respects every other label. At $q$ the desired changes divided by two are integer vectors on active progressions, of sum zero on each. There is an integral Laurent polynomial $D_1$ supported on active indices such that
$$
 (1-X^u)D_1
\tag{25}
$$
induces these changes. Indeed the step on $j$ is a unit modulo $q$, so cyclic differences realize every zero-sum row. Choose $D_1$ reciprocal in grade $l=n-1-u$, by taking one representative progression in each pair and reflecting. Then (25) has the required negative reversal.

Write
$$
 V=X^{-u(q-1)/2}U_q(X^u).
$$
This is reciprocal in grade zero and preserves active support. We claim in $\Lambda$ that
$$
 D_1\in VQ .
\tag{26}
$$
Multiplication by $V$ is injective over the rationals, with determinant $q^L$ since $V(1)=q$. Let $B_1$ be the unique rational class with $VB_1=D_1$. Thus only denominators at $p$ need to be ruled out in $\Lambda$.

Work first over the rationals with denominators prime to $p$, before reducing by $x^L$. On the original $q$-cycle twice (25) gives the difference between (21) and the old lift's profile. Both are cyclic multiples of $x^K$. Thus
$$
 2(1-X^u)D_1=x^K I+(1-X^q)J
$$
for integral Laurent polynomials $I,J$. Divide by $x$ and reduce modulo $x^L$. Since $2U_u(1)=2u$ is a unit at $p$, $D_1$ is a multiple of $U_q(X)$ over this local ring. The polynomial $U_q(X^u)$ is divisible by $U_q(X)$ by evaluation at roots, and their quotient has value one at one. Thus $B_1$ has no denominator at $p$ either, and is integral in $\Lambda$.

Since $D_1$ is in $Q$ and $V$ preserves $Q$, some odd multiple of $B_1$ belongs to $Q$ by the determinant on $Q$. By (14) this proves (26). We also need a reciprocal representative of $B_1$ with active support. A representative plus its reverse in grade $l$ gives this for $2B_1$ by uniqueness. For $q^L B_1$ use the finite geometric series for $V^{-1}$ about $q$, truncated at degree $L-1$ in $V-q$. After multiplying by $q^L$ all coefficients are integral. The resulting polynomial times $D_1$ is reciprocal in grade $l$ with active support. Combine these two representatives by the coprimality of $2$ and $q^L$. Denote the resulting representative by $B_2$.

Now add
$$
 2(1-X^u)(D_1-VB_2)
\tag{27}
$$
to the lift. Divisibility by $x^K$ follows from (26). All coefficients are even, reversal is negative, and the frozen progressions are unchanged. The subtracted part has the factor $1-X^{uq}$ with the other factor supported on active indices. It changes no progression totals at $q$, and (25) changes none of the other prescribed totals. This proves the lemma.

Apply Lemma 5 successively. Henceforth $H$ is the resulting lift. It has all the prescribed counts, but we have not required its active coefficients to be small.

### 12. Real means on the active sites

We construct real numbers $w_i$ on the length interval, extended by zero, satisfying
$$
 \begin{gathered}
 w_{n-1-i}=-w_i,\qquad
 \sum_i w_i i^j=0\quad(0\le j<K),\qquad
 w_i=H_i\quad\text{on frozen progressions},\\
 \sum_{j\equiv a\bmod q_p}(w_{r+dj}-H_{r+dj})=0
       \quad\text{for every active }r,\ p\le2K,\ a\bmod q_p,\\
 |w_i|\le1-\delta\quad\text{at every active site in the interval},
 \qquad
 \delta=\frac{h+2^t}{nK^C}.
 \end{gathered}
\tag{28}
$$
In the last line choose a sufficiently large absolute $C$.

Start on each active progression by giving every class $j\bmod T$ a constant value, its prescribed sum divided by its actual size. It matches the binary targets. The available margin at each site is at least the quantity in (20) divided by $n$, with the stronger versions of (20) on their respective sets. For each odd prime add the function
$$
 \frac{q_p}{m}\left(J_{r,j\bmod q_p}-A_r/q_p\right).
\tag{29}
$$
By (23) and (24) even the total costs less than half the margin on every progression for large $K$, since the large terms use only $r=1,d-2$. Keep the frozen signs.

Here and below the size of the *error in a sum* is distinct from the size of the sum itself. Each required progression total at each residue is correct up to $K^C$. To see this, a function of period $a$ summed on a class of a coprime period $b$ has error at most $2a$ times its sup norm from its mean times the class size, by dividing into complete sets. The binary initialization has mean $A_r/m$ up to $O(T/m)$. Each term (29) has period mean zero. On its own class it supplies the prescribed change up to the rounding of $m/q_p$ to a class size. These facts give the stated error, including for the total without a residue restriction.

Use shifted Legendre polynomials $P_j$ orthonormal on $[0,1]$ for $1\le j<K$. They and their first derivatives are bounded by $K^C$ there, by the usual bound of one before normalization and Markov's inequality. For an arithmetic progression in the grid $i/n$, the sum of $P_j(i/n)$ differs from its size times the integral by $O(K^C)$, by rectangular sums including the two ends. Apply this separately to the classes in each periodic term above. The integral is zero. On frozen progressions use the constant baseline first and charge $O(K^C)$ per flip. Thus, for the current full row, errors in the positive-degree ordinary sums in this basis are at most
$$
 K^C(1+J),\qquad
 J=\begin{cases}
 t(2^{3t/2}+2^t),&\text{some progressions frozen},\\
 0,&\text{otherwise}.
 \end{cases}
\tag{30}
$$

Now correct simultaneously on active positions using two lists of functions on those positions.

* $P_j(i/n)$ for $1\le j<K$.
* On each active progression, its indicator times $\sqrt d$, and this function times $\exp(2\pi\mathrm i a j/q_p)$ in the local index $j$ for $1\le a<q_p$ and every $p\le 2K$.

In the second list there are no repeated frequencies within a progression. For the Gram matrix with inner product normalized by $1/n$, the first diagonal block is $(1-f/d)I+O(K^C/n)$ entrywise where $f\le2$ counts frozen progressions. This follows by the same rectangular sums for products. The second block is $I+O(K^C/n)$ by complete periods, since the product of two periods is polynomial. The mixed entries are $O(K^C/n)$ by the rectangular sums on residue classes. The dimension is polynomial and $1-f/d$ is bounded below. Thus the inverse has bounded operator norm for large $K$.

For the second list we prescribe the linear functionals at $H$. The indicators fix the ordinary degree zero as well, since $H$ and the frozen signs are already compatible. The inverse matrix supplies an additive correction of sup norm at most $K^C(1+J)/n$, by (30) and the progression errors. Take real parts, and then average with the negative reverse. This preserves all required equalities by conjugation and reversal. The correction fits within the remaining margins because with freezing we have the stronger active bound with $2^{2t}$, and without it $J=0$. This proves (28). On the two active progressions $1,d-2$, the last line even holds with
$$
 \delta_*=(h+2^{T/2})/(nK^C)
$$
in place of $\delta$, by the same comparisons.

### 13. A small polynomial modulo integers

We need Fourier inversion on the active sites alone. First consider one progression. In this section $\|a\|_\infty$ denotes the largest magnitude on the indicated finite grid, and $c>0$ is any fixed constant.

**Lemma 6.** Suppose $m=n/d$ as in (12), $n\ge2^K$, and
$$
 a_j=B_0(j)+g_j,\qquad \deg B_0<K,\qquad g_j\in\mathbb Z,
 \qquad \|a\|_\infty\le 2^{-ct}\quad(0\le j<m)
\tag{31}
$$
for a real polynomial $B_0$. Then for large $K$ the row is the restriction of a sum of a polynomial of degree below $K$ and periodic functions with prime-power periods
$$
 e\le C_c K\log K/t .
\tag{32}
$$
The extension differs from $B_0$ by integers on all of $\mathbb Z$.

We include the proof since the absence of time-dependent nonconstant frequencies in (32) and the little saving over $K$ will both be used.

Set $R=K^6$. There is an integer polynomial $C_0$ of degree at most $R$, with coefficients $0,\pm1$, unit ends and a zero of order at least $K$ at one. Compare subsets of $0,\ldots,R$ by sums of the powers through $K-1$. The log of the number of lists is $O(K^2\log R)=o(R)$. Subtract two equal lists' indicator polynomials and remove any initial zero coefficients.

With $S$ the forward shift, each $C_0(S^b)a$ is integral wherever it fits for $b\ge1$, and zero by (31). Extend $a$ to all integers by $C_0(S)a=0$. The extension of $g$ is integral since $B_0$ satisfies the recurrence and the ends are units. Each $C_0(S^b)a$ for $1\le b\le R+1$ satisfies this recurrence and is zero on at least $R$ sites in succession, hence zero everywhere. Any common root of the corresponding polynomials is nonzero and repeats a power among its first $R+1$ powers. Its order is at most $R$.

Taking the polynomial greatest common divisor in the shift and using the basis of powers times polynomials for a constant-coefficient recurrence gives
$$
 g_j=\sum_{e\le R}\ \sum_{\zeta\ \mathrm{primitive\ of\ order}\ e}
            \zeta^j P_\zeta(j).
\tag{33}
$$
The basis assertion follows, for example, by separating the relatively prime factors $(X-\zeta)^{a_e}$ and taking ordinary differences after division by $\zeta^j$. The coefficients lie in the common cyclotomic field by solving the unique linear system. Conjugate roots have conjugate coefficients since $g$ is integral. Write $a_e$ for one plus the degree at those roots, zero if absent. Increase $a_1$ to at least $K$.

### 14. Bounding the orders in a small row

Use natural logs. For every $a_e>0$ except $e=1$ with $a_1=K$, put $h'=a_e-1$ and let $\beta_\zeta$ be $h'!$ times the leading coefficient. In (33) that coefficient is unchanged on passing to $a_j$. We use two estimates.

First, for every $1\le l\le R$ apply the average of shifts $0\le b<el$ with coefficients $\zeta^{-b}/(el)$, repeating each average $R$ times. At any frequency of order $l$ different from $\zeta$ the average lowers the degree until the term disappears. At $\zeta$ it preserves the leading coefficient. The total cost in length is $O(R^4)$ and the sup norm cannot increase. Divide out $\zeta^j$ and take $h'$ differences at stride $\lfloor m/(2h')\rfloor$ when $h'>0$. This gives at every conjugate
$$
 |\beta_\zeta|\le
 2^{-ct}\left(6\max(1,h')/m\right)^{h'} .
\tag{34}
$$

Second, using $\Phi_1=X-1$ and the ordinary cyclotomic polynomials, apply the polynomial in $S$ obtained by removing one factor $X-\zeta$ from $\prod_l\Phi_l^{a_l}$ to $g$ at zero. The result is the nonzero algebraic integer
$$
 \zeta^{h'}\beta_\zeta\Phi'_e(\zeta)^{a_e}
             \prod_{l\ne e}\Phi_l(\zeta)^{a_l}.
\tag{35}
$$
Indeed $(S-\zeta)^{h'}$ extracts the factorial and the power $\zeta^{h'}$.

We recall the elementary resultant calculation of Louboutin. At primitive order $e$, the product of the magnitudes of $\Phi_l(\zeta)$ over all conjugates is one unless the larger of $l,e$ is the smaller times a positive power of a prime $p$. In that case it is $p^{\phi(\min(e,l))}$. One way to see this is to take the product of $\lvert\zeta-\xi\rvert$ over both primitive roots. A pair's quotient must have prime-power order to contribute a nonunit norm, since $\Phi_m(1)$ for $m>1$ is one except at prime powers. For a fixed prime the components away from it must agree. This forces equal prime-to-$p$ parts. The unequal $p$-parts then give quotients of the larger $p$-power order. Counting the pairs with the common component gives exactly $\phi(\min(e,l))$ full sets of conjugates, by invariance under unit powers. Also $\Phi'_e(\zeta)$ divides $e\zeta^{e-1}$ in the algebraic integers.

Write $v_e=\phi(e)a_e$. For two orders related as above give a smaller neighbor $l$ weight $w_{el}=\log p$ and a larger one weight $w_{el}=\phi(e)\log p/\phi(l)$. Combining (34) and the norm of (35) yields
$$
 h'\log m+c t\log 2\le
 C a_e\log K+\phi(e)^{-1}\sum_{l\sim e} w_{el}v_l .
\tag{36}
$$
The row sum of weights is $O(\log K)$. Smaller neighbors cost at most $\log e$. For larger ones sum $2\log p/p^i$ through $p^i\le R$, using $\lfloor R/p^i\rfloor\ge R/(2p^i)$ in $\log(R!)$.

If the maximum positive $v_e$ occurred at a tested entry, (36) would bound its left side by $O(a_e\log K)$, impossible since $\log m\ge K\log 2-O(\log K)$ and $t\asymp K^{1/3}$. Thus $a_1=K$ and every $v_e\le K$. After multiplication by $\phi(e)$, (36) now gives for $e>1$ present
$$
 a_e-1=O(\log K),\qquad \phi(e)\le C_c K\log K/t .
\tag{37}
$$

If any order with two different prime factors occurred, take the largest. It has no larger neighbor present, and no neighbor one. Its right side in (36) is $O((\log K)^2)$ by (37) and the smaller weights. This is impossible. At a prime power all remaining neighbors other than one have the same prime, contributing $O((\log K)^2)$ after division by $\phi(e)$. The term from one is $K\log p/\phi(e)\le K\log2$. Hence $h'\ge1$ is impossible in (36), including at $e=2$, since $ct\log2$ absorbs the logarithmic errors. Finally $\phi(e)\ge e/2$ at a prime power. This proves Lemma 6.

### 15. A common polynomial across progressions

Let $B_0(i)$ now be one real polynomial of degree below $K$ on the original indices. On each active progression suppose its centered fractional part $a_i$ on the length interval satisfies
$$
 |a_i|\le2^{-ct},\qquad
 |a_i|\le2^{-cK}\quad\text{if }i\bmod d\in\{1,d-2\}
\tag{38}
$$
for some fixed $c>0$. Apply Lemma 6 with local variable $j$. Express the polynomial part back in $i=r+dj$, calling it $P_r(i)$.

**Lemma 7.** Positive-degree coefficients of $P_r$ are the same for all active $r$. Consequently for the extension supplied by Lemma 6,
$$
 \sum_{i\bmod d\ \mathrm{active}} a_i(w_i-H_i)=0 .
\tag{39}
$$

The distinction between two sizes in (38) is useful. A residual polynomial on each progression separately could have a different slope. Even after an integrality condition there is a small denominator at the alternating frequency. We first compare the slopes within each parity, then use one progression of each parity for the stronger estimate.

**Proof.** Let $J$ be the least common multiple of the integers up to the bound (32). Even the factorial bound gives $\log J=O_c(K(\log K)^2/t)=o(K)$. To separate the positive-degree parts suppose there is a largest $a\ge1$ at which they differ. Fix an active $s$ and put
$$
 C(i)=\Delta_{dJ}^a(B_0-P_s)(i),
 \qquad \Delta_u g(i)=g(i+u)-g(i).
$$
Since this difference kills all the periodic terms, on each active progression and for all integer indices we have
$$
 C(i)\equiv c_r=\Delta_{dJ}^a(P_r-P_s)\pmod1.
\tag{40}
$$
The quantity on the right is a constant by choice of $a$. In particular $\Delta_d C$ is integer-valued at all active positions. Its degree is below $L=K-1$. By (14), $2^A\Delta_d C$ takes integer values everywhere. Indeed evaluating a polynomial of degree below $L$ on the exponents is a linear functional on the Taylor ring, as is seen on the binomial basis.

Here is the denominator bound we need. For $b_i=2^A C(i)$ the profile $b_0,\ldots,b_{d-1}$ repeated with period $d$ agrees modulo one with a polynomial of degree below $K$. Its $K$th cyclic differences are therefore integral. At a root $\zeta$ of order $2u$ dividing $d$, the profile's evaluation multiplied by $(1-\zeta)^K$ is the evaluation of an integer polynomial. Thus multiplication by $2^{\lceil K/u\rceil}$ suffices to make the value an algebraic integer, by §2. The values for primitive roots of the same order are conjugate by the difference formula, regardless of the initial real entries. When recovering a difference of two entries by Fourier inversion, the value at one cancels. For equal parities the value at minus one cancels as well. The remaining sums, after clearing the indicated denominators, are rational algebraic integers by conjugation. This proves for active $r,r'$ that
$$
 \begin{aligned}
 d\,2^{A+K}(c_r-c_{r'})&\in\mathbb Z,\\
 d\,2^{A+\lceil K/2\rceil}(c_r-c_{r'})&\in\mathbb Z
                  \qquad(r\equiv r'\bmod2).
 \end{aligned}
\tag{41}
$$

Take a stride $D'$ which is $dJ$ times the integer part of $n/(3a dJ)$. It is at least $n/(4a)$ for large $K$. The large-stride differences must be compared at a common argument, even though the progressions start at different sites.

On the grid $i=r+dJz$ in the interval, the row is $P_r(i)$ plus a constant. For a polynomial $Q$ of degree below $K$ on $[0,n-1]$ with sup norm $M$, Markov's inequality gives $\|Q'\|_\infty\le 2K^2 M/(n-1)$. Every real point of this interval is within $dJ$ of the grid. Thus the sup norm on the whole interval is at most twice that on the grid for large $K$. Apply this to $P_r$ plus that constant, then to the corresponding polynomial for $r'$. Taking the large-stride differences now from a common starting point zero gives
$$
 |c_r-c_{r'}|\le
 4(8a dJ/n)^a
 \begin{cases}
 2^{-cK},&\{r,r'\}=\{1,d-2\},\\
 1,&\text{otherwise}.
 \end{cases}
\tag{42}
$$
Here we used exact scaling of the top difference of a polynomial of degree at most $a$. Since $n\ge2^K$ and $A+\log_2(dJ)=o(K)$, (41) and (42) force equality within each parity and also for the pair $1,d-2$. These progressions have opposite parity. This contradicts the choice of $a$.

The periodic terms in Lemma 6 fit inside the $q_p$ of §8 and include any separate constant as needed. Equation (39) now follows from (28) for those terms and (6), (28) for the common ordinary polynomial. This proves the lemma.

### 16. Getting signs

We finish by a finite Fourier argument. On active sites let signs have means $w_i$ and be independent. In the reflected problem choose independently only on the first half, imposing opposite signs on their mates. On frozen progressions use the actual signs. Write
$$
 M=2^{(K+2)\lceil\log_2(2n)\rceil},\qquad C_1=1+K\log M.
$$
It suffices to get (1) modulo $M$, since the absolute sums are smaller. By character orthogonality the success probability is the average, over all coefficient lists modulo $M$ of length $K$, of the expectations
$$
 \mathbb E\exp\left(2\pi\mathrm i\sum_i f_i P(i)\right),
 \qquad P(i)=\frac{1}{M}\sum_{j=0}^{K-1}a_j i^j .
\tag{43}
$$

Use representative sites $I$ consisting of all active sites, or the active first half when folded. Put $B_0(i)=2P(i)$ or $2(P(i)-P(n-1-i))$, respectively. Let $a(i)$ denote the reduction of $B_0(i)$ to $[-1/2,1/2)$ and set
$$
 V_0=\sum_{i\in I}\frac{1-w_i^2}{4}\,a(i)^2.
$$
The magnitude in (43) is at most $\exp(-8V_0)$ by squaring each sign factor and using the sine bound on this interval. All terms with $V_0>C_1$ together have total magnitude less than $1/2$ before averaging.

Consider any other term. Unfolding can at most double the sum with the squared reductions. Each active progression therefore has sum of squares at most $8C_1/\delta$, or $8C_1/\delta_*$ on the two distinguished progressions. To get a pointwise estimate, use the polynomial $C_0$ of §13 at each site of this progression. Apply it in the longer direction at all strides up to $\lfloor(m-1)/(2R)\rfloor$. The results are integers. Since its initial coefficient has magnitude one, the distance of the starting value to an integer, namely its absolute value, is bounded by the sum of the other magnitudes in each stencil. Square by Cauchy's inequality and add over strides. Each other site occurs at most $R$ times. Thus the maximum squared is at most
$$
 \frac{O(R^3) C_1}{m\delta},
\tag{44}
$$
with the same improvement on the distinguished pair.

For $n\le2^{K+1}$, $C_1$ is polynomial in $K$, so (28) gives (38) for some absolute $c>0$. If $n>2^{K+1}$, $h\gg n/T$ for large $T$ and (44) is at most $K^C(\log n)/n$, giving the same conclusion. In either range
$$
 C_1\max |a(i)|=o(1).
\tag{45}
$$
For the second range this follows from the same bound since $K^C(\log n)^{3/2}/\sqrt n$ is uniformly small there.

### 17. The phase and the two symmetry choices

Extend the small row by Lemma 6. In the folded case it is antisymmetric on all active indices, including outside the interval. This holds inside by (38) and absence of ties. It extends because on a fixed class modulo $dJ$ the sum of the two rows under reversal is a polynomial of degree below $K$ with more than $K$ zeros. Here $J$ is as in Lemma 7.

In (43) subtract $H$ from the word inside the sum. This makes no change by (6). The frozen contributions now vanish. Unrestricted, the exponent is $\pi\mathrm i\sum B_0(i)(f_i-H_i)$ on all active indices. Folded, the same formula holds on just the representatives $i<n/2$ of the active indices, including negative indices. In either case we extend $f,w$ by zero. Every difference $f_i-H_i$ is even by (6). Thus we can replace $B_0$ by the extended reduced row of Lemma 6, since the two differ by integers. By (39) we can next replace $H$ by $w$. In the folded sum this uses that each half of the sum in (39) is the same. We have obtained exactly
$$
 \prod_{i\in I}\mathbb E\exp\left(\pi\mathrm i\,a(i)(f_i-w_i)\right).
\tag{46}
$$
This step is the reason for requiring an integral lift even though the means themselves are real.

The factors in (46) have real part greater than $1/2$ for large $K$. By centering and the cubic sine error their imaginary parts are bounded by $C(1-w_i^2)|a(i)|^3$, with $C$ absolute. The sum of the absolute arguments is therefore $O(C_1\max|a(i)|)=o(1)$ by (45). Thus every such expectation has nonnegative real part and the zero character contributes one. The probability of success exceeds $1/(2M^K)$.

This proves reflected existence. For independent signs on all active positions, the probability of either specified reflection is at most
$$
 \left(\frac{1+(1-\delta)^2}{2}\right)^{(d-f)m/2}
 \le \exp(-c' n\delta)
$$
for an absolute $c'>0$, using the number $f\le2$ of frozen progressions. Since $C_1=o(n\delta)$ by the two ranges used in §16, even twice this bound is smaller than the probability of success. This gives a word with neither reflection. Together with §2 this proves Theorem 1.

## Part C. A certificate from an adaptive partition

### 1. The question and the range

A sign word of length $n$ gives $F(X)=\sum_{0\le i<n}f_i X^i$, with $f_i\in\{1,-1\}$. Write $x=1-X$. Order at least $K$ at one means $x^K\mid F$, or equivalently $\sum f_i i^j=0$ for $0\le j<K$, using $i^0=1$. The equivalence follows by the triangular relation between powers and falling factorials. Reflection means $f_{n-1-i}=\sigma f_i$ with a common $\sigma=\pm1$.

Fix
$$
 T=2^v,\qquad K=T-1,\qquad N=2^K,\qquad n/T\text{ a positive odd integer}.
\tag{1}
$$
In this part $v$ is sufficiently large. Modulo two, $F$ becomes $U_n=1+\cdots+X^{n-1}$ with order exactly $K$, since $U_T=x^K$ modulo two and $n/T$ is odd. Order at least $K$ therefore means exact order $K$, and the only possible reflection has $\sigma=-1$ by reversal of the first nonzero Taylor term. Also $F(-1)$ is an odd multiple of $N$. We may negate all the signs.

The main odd prime $p$, its cost coefficient $w$, and the scale $D$ are as follows.
$$
\begin{array}{c|c|c}
 \text{condition}&p&w\\\hline
 3\nmid n&3&2\\
 3\mid n,\quad n\equiv2,8\bmod10&5&6\\
 3\mid n,\quad n\equiv4,6\bmod10&5&8
\end{array}
\qquad D=p^{T/(p-1)-1}.
\tag{2}
$$
On the cycle of length $p$ let $c$ satisfy $2c\equiv n-1\bmod p$. Write $\mu$ for the number of sites in $[0,n)$ over $c$. Here and below a site is an integer. The integer $\mu$ is even by reflection of the sites. Define
$$
 s=\lceil\log_2 K\rceil,\qquad a=2+\nu_p(\mu),\qquad q=p^a .
$$
We shall use the condition
$$
 q s^2\le K .
\tag{3}
$$
The window of interest is
$$
 N\le n\le N+(w+1)D.
\tag{4}
$$
It lies below $2N$ for large $v$. Thus we can always orient a possible word by $F(-1)=N$.

**Theorem 1.** On (1), (2), (4) and under (3) there are polynomial bit certificates for each of the following positive answers.

* A word of order $K$ exists.
* Such a word with negative reflection exists.
* Such a word with neither reflection exists.

The first and third answers coincide. For $p=5$ the second assertion about certificates holds even without (3), and at $w=8$ all three do. All these claims are uniform for sufficiently large $v$. Bit cost is polynomial in the bit length of $n$, including a bound on the certificate read.

For fixed $T,p,w$ the fraction of lengths subject to (1), (2), (4) that fail (3) is $O(s^2/K)$. Indeed on each residue modulo $2p$ the class $c$ is fixed, and $\mu$ grows by two per step of $2p$. Include the factor of three for $p=5$ and the binary restriction. The corresponding change in $\mu$ is still a unit at $p$. Failure requires divisibility by a power of $p$ greater than $K/(p^2s^2)$. The interval contains exponentially many lengths on each required progression.

The condition (3) restricts the present construction. Parts E and S complete the certificate argument. The proportion is among the stated progressions, with no assertion about the fraction among lengths missed by other tests. There is no practical lower starting value of $v$ claimed. Exhaustion of the finitely many smaller orders in (4) is enough for the complexity interpretation.

### 2. First restrictions on the signs

Let $A_i=(-1)^i$ and also write $A$ for the corresponding polynomial on $[0,n)$. Describe changes of signs by
$$
 H_i=(-1)^i z_i,\quad z_i\in\{0,1\},\qquad F=A-2H.
\tag{5}
$$
Then the number of changes is $L=(n-N)/2$. At any odd modulus $m$ the class sums of $A$ have absolute values at most one. For the class sums $S$ of the signs at that modulus we obtain
$$
 \|S\|_1\le 2L+m,\qquad
 S=x^K G\bmod(X^m-1),\qquad S_j\equiv A_j\bmod2 .
\tag{6}
$$
The class-sum notation on the right is used at $m$. A quotient $G$ is integral. Conversely, in the proof we must realize the ordinary Taylor condition in addition to class data.

For $m=p^b$ the entries of any cyclic multiple in (6) are divisible by
$$
 W_m=p^{\lfloor(K-m/p)/\phi(m)\rfloor}
\tag{7}
$$
when $K\ge m$, where $\phi$ is Euler's function. Indeed reducing $x^m$ using $(1-x)^m=1$ costs at least $(m-i)/\phi(m)$ factors of $p$ on the term $x^i$, $1\le i<m$. The valuation of its binomial coefficient is at least $b-\nu_p(i)$, which is at least two when $i<m/p$. Reduce to degree at most $m-1$ and round up the total cost. At $p$ this gives $D$.

Subtract $c$ from the labels at $p$. At three the smallest vectors $S/D$ are $(0,1,-1)$ up to negation. At five the necessary tests in addition to parity are zero sum and vanishing first and second moments modulo five. Indeed at a primitive fifth root $\zeta$, $(1-\zeta)^4$ is associated to five by multiplying over the primitive roots. The remaining three factors of $1-\zeta$ impose precisely those further tests by reduction of $\Phi_5(1-x)$ modulo five. The odd labels are $\pm2$ at $w=6$ and all nonzero labels at $w=8$, by counting consecutive sites. Exhaust the even entries $0,\pm2,\pm4$ and odd entries $\pm1,\pm3$ with sum zero and absolute sum at most eight. Each absolute entry is at most half the absolute sum. The smallest lists up to simultaneous negation, including the case of three, are
$$
\begin{array}{c|l}
w&S/D\\\hline
 2&(0,1,-1)\\
 6&(0,-2,1,-1,2)\\
 8&(0,-3,-1,1,3),\ (0,-1,3,-3,1),\ (-4,1,1,1,1).
\end{array}
\tag{8}
$$
Their absolute sums are $w$. An increase costs at least two more, so no other option occurs under (4) by (6). In particular $n\ge N+wD-p$ is necessary.

The last entry of (8) at $w=8$ is special. Only there does the zero disappear, and only there does negative reflection already fail on the base cycle. For $w=8$, without requiring reflection, the test is precisely $n\ge N+8D$, with an asymmetric witness on success. For completeness §18 proves this by the same certificate argument with one reserved change. The preceding vectors of (8) all have a single zero.

The equal-moment formulation is standard (Buhler, Golan, Pratt and Wagon). Arithmetic comparisons with the alternating word in this problem include Astra’s work in Equipow. Here we seek a short proof of a positive answer even when a primary sum is zero. The determinant used below is related to interpolation by Bhargava’s prime orderings. The changing weights, the number of required refinements and the final signs will all be handled directly.

### 3. A certificate with one vanishing class sum

Return to the original labels. Fix any of the lists in (8) with a zero, with either orientation of that list, and prescribe $S$ at $p$ together with $F(-1)=N$. We distinguish two versions. The ordinary version has no reflection requirement. The paired version requires negative reflection. In the ordinary version and in the paired version at three require (3). Call this the case with additional classes. For the paired version at five use no additional classes, regardless of (3). In particular (3) is still required here for an ordinary **specified** row with a zero at $w=8$. In Theorem 1 we have the freedom to use a row without a zero in this case.

**Theorem 2.** In this setting a solution with the prescribed data exists if and only if the following certificate exists. In the ordinary version success also gives a solution with neither reflection and the same data. The test uses polynomial bit cost for a supplied certificate.

We give precise bounds with substantial slack. Put
$$
 A_0=\lceil K/s\rceil,\qquad B=\lceil K/500\rceil,
 \qquad H_0=K^{30000}.
$$
For each prime $\ell\le B$ let $Q_\ell$ be its largest power at most $B$. In particular $p$ is among these primes.

A cell is a progression on the whole integer line, of the form
$$
 i=r+d_r j,\qquad 0\le r<d_r,\qquad d_r=2p^{b_r},\qquad 1\le b_r\le A_0 .
\tag{9}
$$
The parameter $j$ is its local coordinate. The notation $r$ will also index a cell, including its stride. Use a partition into at most $K^7$ cells, obtained by starting with the $2p$ residues and repeatedly splitting one cell into its $p$ children. The actual segment of a cell lies in $[0,n)$. A frozen cell lists at most $K^{30100}$ actual changes in its segment and has no other changes. An active cell gives a total count $h_r\ge H_0$ of changes there. All counts are bounded by the segment sizes. Require $L$ changes altogether, with signs as in (5) giving the prescribed $S$ at $p$.

The following whole cells must be active.

* For each noncentral residue modulo $p$, require one of the two depth-one cells over it, with $h_r\ge D/4$. Require both parities among these cells. We call these the main cells.
* In the case with additional classes, take each residue $y$ over $c$ at size $q/p$. Require two distinct children at $q$, with one cell over each of those children at depth $a$, having $h_r\ge W_q/4$. Also require somewhere over $c$ one cell of each parity at depth $a$ with $h_r\ge W_q/(6q)$. These can include the ones just selected.

Use the term required cells for the main and additional selections. Each distinct child means a distinct residue modulo $q$, independently of the parity in (9). All references to parity of a cell mean the parity of its sites.

Finally supply an integer Laurent polynomial $H$ supported on the whole active progressions and the frozen changes. Its coefficients on the latter are exactly the signed changes (5). No sign or range limit on the active coefficients is imposed at this stage. Check
$$
 \begin{aligned}
 x^K&\mid A-2H,\qquad
 |H'(-1)+(n-1)L/2|\le nD/K^{1000},\\
 \sum_{i\in r} H_i&=(-1)^r h_r=:H_r^*,\\
 \lvert \sum_{i\in r,\ j\equiv t\bmod Q_\ell} H_i-H_r^*/Q_\ell\rvert
 &\le h_r/K^{1000}
 \quad(0\le t<Q_\ell).
 \end{aligned}
\tag{10}
$$
Here $i\in r$ runs over an entire active cell with local coordinate $j$. Its finite coefficients may include sites outside $[0,n)$. Require the last condition at every indicated prime. In the paired version require the partition and counts to match under the reflection $i\leftrightarrow n-1-i$, the frozen changes to be paired, and
$$
 H(X)=-X^{n-1}H(1/X).
\tag{11}
$$
There is no fixed cell, since the parity changes. The value in the absolute signs on the first line of (10) is then zero, by differentiation and $H(-1)=L$.

Use at most $K^{12}$ terms of $H$ on active cells, with absolute indices and coefficients of at most $K^{20}$ bits, requiring also $|i|\le 2n$ for every index. In the test for (10) only the first $K$ Taylor coefficients of $A=(1-X^n)/(1+X)$ are needed. All operations use polynomial bit cost, by series division at one or by binomial evaluation on signed indices. A reader can reject lists exceeding the stated bounds as soon as the bounds are reached. The claims concern polynomial growth, without an assertion of small practical constants.

### 4. Why these data are enough to try

Here is the proof plan. Suppose first that there are actual signs. They give a starting lift $H$ with the Taylor condition and the counts. They do not have to give the local balance or derivative in (10). We change this integer lift for those purposes.

To do so, we need control over transfers of class totals among the children of cells where we allow changes. The dual question asks how accurate a polynomial must be if it takes integer differences on every such progression. At $p$ the available progressions can miss many residues. We select a partition where those missing residues cause a cost smaller than the available counts. At the other primes the same support still gives full interpolation. The derivative condition can be treated separately using the two opposite parities over the central class, or by pairing.

In reverse, the desired means of the signed changes should be small on many cells. We can make them close to uniform on each cell and still match the counts and moments in (10). When testing those moments by characters, a small phase on a very thin cell can have extra periodic terms. The main work is to show that the supplied lift and the real means agree on every such phase. This is where the selection of whole cells in §3 is used again.

### 5. Weighted interpolation on the chosen cells

For a prime $l$, a rational number is integral at $l$ if its denominator in lowest terms is prime to $l$. A denominator cost $b$ at $l$ means valuation at least $-b$. We use this terminology also for all ordinary coefficients of a polynomial. The binomial basis shows that a polynomial of degree at most $b$ integral at $l$ on the integers has coefficient cost at most $\nu_l(b!)\le b/(l-1)$. A progression with step prime to $l$ can replace the integers here, by approximating each integer to arbitrary precision modulo powers of $l$.

Let $\mathcal A$ be a collection of active cells, including the required ones. Use the integral column
$$
 V(i)=(1,i,\ldots,i^{K-1})^{\top}.
$$
At $p$ use the module generated by all $d_r V(i)$ for $i\in r$, $r\in\mathcal A$, over the rationals integral at $p$. Its dual consists of rational polynomials $f$ of degree below $K$ with
$$
 d_r f(i)\text{ integral at }p
       \qquad(i\in r,\ r\in\mathcal A).
\tag{12}
$$
For each active cell let $e_r$ be the least nonnegative integer bounding the denominator cost of the coefficients of
$$
 d_r f(r+d_r j)
\tag{13}
$$
as polynomials in $j$, for every such $f$. It is finite even by the binomial bound.

**Lemma 3.** In the case with additional classes let
$$
 \beta=\sum_{l=1}^{a-1}p^{-l}+
                 \frac{p}{2(p-1)p^{a-1}} .
$$
Otherwise let $\beta=5/16$. For (12) one has the following bounds, where the implicit constants are absolute.

* The coefficients of $f$ cost at most $\beta K+O(\log K)$ at $p$. In both cases $\beta\log_2 p<0.93$.
* On a main cell, $e_r\le(\beta-1/p)K+O(\log K)$. This bound also applies to the coefficients of $f(c+p j)$ in the case with additional classes. In either case $\beta-1/p<1/(p-1)$.
* On each required additional cell, $e_r\le K/(2\phi(q))+O(\log K)$.
* On any cell at depth $A_0$, $p^{e_r}\le K^3$.

**Proof.** In the case with additional classes, interpolate at $K$ distinct sites apportioned equally to the $p$ primary residues up to unit errors. For every noncentral residue use the main progression. Above $c$ apportion its sites equally through depth $a-1$, splitting among all $p$ children each time. At the final depth split between two of the required children over each parent. To bound the coefficients on any specified additional cell include it in these choices. Equal allocation can be made with errors at most two at all the indicated levels, since an error is divided by the number of children and then increased by at most one. Inside every chosen terminal progression use consecutive local indices.

Consider the $p$-valuation in a Lagrange denominator $\prod_{j\ne i}(i-j)$ over this set of sites. It adds the numbers of other sites sharing the residue of $i$ at each positive depth. In a main progression this costs at most $K/(p-1)+O(\log K)$. For a central site the cost through depth $a-1$ is at most $K\sum_{l=1}^{a-1}p^{-l}+O(a)$. At depth $a$ the count is at most $K/(2p^{a-1})+O(1)$. Beyond that depth use the factorial bound in local indices, adding at most the last count divided by $p-1$, up to a bounded error. This gives $\beta K+O(\log K)$ in total, also covering the main sites. The values of $f$ used in interpolation have cost at most $a=O(\log K)$. This proves the first assertion.

On writing the variable of interpolation as $c+p j$, at least $K/p-O(1)$ numerator factors contribute a factor of $p$ to all coefficients. The same holds for any other primary label. For a required additional cell, write the variable as $r+d_r j$. Through depth $a-1$ subtract at least $K\sum_{l=1}^{a-1}p^{-l}-O(a)$ from the cost, and at depth $a$ at least $K/(2p^{a-1})-O(1)$. The upper bound that remains is as stated. If there are no additional classes, use $K/4+O(1)$ sites in each of the four main progressions at five. The total cost bound is $5K/16+O(\log K)$ and the first improvement is at least $K/4-O(1)$.

For the last assertion, at depth $A_0$ all coefficients of (13) of degrees at least $s$ are integral at $p$. Indeed the substitution gains $sA_0\ge K$ there, more than the global cost bound. The polynomial left on deleting those terms is integral at $p$ at the integers. Apply the binomial bound through degree $s-1$. Finally $\beta$ with additional classes is at most $7/12$ for three or $13/40$ for five, proving the numerical statements. This proves Lemma 3.

### 6. Refinement of a partition

Assume a word as in Theorem 2 is given. Use the active counts of its actual changes, including in intermediate cells. In each noncentral primary residue at least $(D-1)/2$ changes are made on one parity, by the difference of the two parity counts in (5). The zero sum of $S$ gives both parities among the forced choices. For additional classes start the entire center at depth $a$. Each parent at depth $a-1$ has $\mu/p^{a-2}$ sites, even and prime to $p$. The sizes of its children differ by at most one, so at least two are odd. Each such child by (7) requires at least $(W_q-1)/2$ changes of one parity. Since the total signed changes over $c$ are zero, both parities occur in counts at least $W_q/(6q)$ somewhere at depth $a$. Here the alternating sum over the even number of sites at $c$ is zero. For paired cells one can include all the reflected selections as well. If the two choices over some parent are exchanged or augmented, the interpolation bound holds separately for each included cell. All required counts exceed $H_0$ eventually since (3) makes $\log W_q$ grow at least as a positive constant times $s^2$.

Initialize all the current cells as active. We claim one can refine so that each active cell satisfies
$$
 h_r\ge H_0,\qquad K^{2000}p^{e_r}\le h_r .
\tag{14}
$$
The required cells already do by Lemma 3 and their counts. Remove any other cell with fewer than $K^{30100}$ changes to the frozen list. If the remaining active cells do not satisfy (14), split a failing one and put its children on the active list, testing again including new removals. In the paired case perform removals and splits with their mates. Lemma 3 ensures that no split is needed at depth $A_0$. We bound the total number of operations.

For the module of §5, take $K$ columns forming a basis with the smallest possible determinant valuation, among selections of generator columns. Such a choice exists. It spans since any other generator has coefficients integral at $p$ by Cramer's rule. The valuation is nonnegative and at most $3K^2$ by taking $K$ consecutive positions on a single main progression and using the Vandermonde determinant. Every refinement or removal shrinks the module or leaves it equal. A proper shrink increases the determinant valuation by at least one, since a change of basis of unit determinant over the local ring is invertible there.

Consider any consecutive set of operations through which the module is unchanged. Choose the minimizing basis from the end of that set. Every cell split for failure of (14) in this set must have had a basis site congruent to it modulo $p^{b_r}$. Otherwise let $i_1,\ldots,i_K$ be the selected sites, with strides $d_1,\ldots,d_K$, none congruent to $r$ at that depth. The coefficients expressing $d_r V(r)$ in the basis are
$$
 \frac{d_r}{d_l}\prod_{j\ne l}\frac{r-i_j}{i_l-i_j}
 \qquad(1\le l\le K).
\tag{15}
$$
They are integral at $p$ since the old module was the same. For $r+d_r t$ the corresponding polynomial coefficients are obtained by multiplying (15) by products of $1+d_r t/(r-i_j)$. These polynomials have coefficients integral at $p$. Consequently (13) has coefficient cost zero on the split cell, contradicting the need for its split. This argument uses congruence modulo $p^{b_r}$ regardless of parity, so it remains valid with balls from opposite parities nested in one another.

Thus at any one depth at most $2K$ split cells in this set can fail (14), one of each parity for each basis site. Include at most as many paired splits. Sum over depths and the at most $3K^2+1$ sets between strict decreases of the module. Include also the operations at strict decreases themselves. The initial number of cells is at most $2p+2q$ with additional classes and $2p$ otherwise. Since each split adds $p-1$ cells, the final number is at most $K^7$ for all large $K$. Freezing does not increase it. This proves the claim without requiring a verifier to construct the partition.

### 7. Transferring totals at the main prime

Start the signed polynomial $H$ with the actual signed changes from the word. We shall keep the frozen coefficients, the active cell totals and $H$ modulo $x^K$. We use (14) to round the totals by local index at $Q=Q_p$ simultaneously on all active cells.

**Lemma 4.** On an active cell $r$ one can transfer any multiple of
$$
 E_r=p^{e_r+3\lceil\log_p K\rceil}
\tag{16}
$$
between any two local residues modulo $Q$, keeping those totals fixed on every other cell and making no change to the other local residues of this cell. This may change individual active coefficients outside the actual word interval.

**Proof.** Use the unscaled columns $V(i)$ of §5 now over the integers. For each active cell use all the differences
$$
 V(i+d_r Q)-V(i),\qquad i\in r,
\tag{17}
$$
and let $\mathcal L$ be the lattice they generate jointly. They span over the rationals the hyperplane of zero constant coordinate. Indeed a polynomial of degree below $K$ constant along even one infinite progression is constant identically. To make the desired transfer it is enough that $E_r(V(i')-V(i))\in\mathcal L$ for two positions of the cell with the chosen local residues. The change between those positions can then be undone on moments by (17), which leaves every prescribed total unchanged. Membership in this lattice is equivalent to taking integer values under all rational linear functionals that are integer-valued on it, by taking a basis and the dual basis.

Write such a functional as a rational polynomial $P$ of degree below $K$, so $P(i+d_r Q)-P(i)$ is integral on every active cell. On the cell $r$ set $g(j)=P(r+d_r j)$. The step-$Q$ difference of $g$ takes integer values on the integers. At all primes except $p$ this gives integrality of $g(j')-g(j)$, since $Q$ is a unit and one can approximate $j'$ starting at $j$ in steps of $Q$.

At $p$ let $\Delta_Q$ denote the step-$Q$ forward difference. On polynomials of degree below $K$ we have
$$
 Qg'(j)=\sum_{l=1}^{K-1}(-1)^{l-1}\frac{\Delta_Q^l g(j)}{l}.
\tag{18}
$$
This is the finite logarithm of translation, from the exponential Taylor formula and nilpotence of differentiation. The higher differences on the right are integral. Thus $f=p^{2\lceil\log_p K\rceil}P'$ satisfies (12), using $Q\le K$. By (13) all coefficients of $g'$ cost at most $e_r+2\lceil\log_p K\rceil$. Integrate between $j$ and $j'$, losing at most another $\lceil\log_p K\rceil$. This proves the required integrality with (16), completing the proof.

Round the totals on each cell by multiples of $E_r$ to within $Q E_r$ of the average $H_r^*/Q$, choosing the last by the sum. This is possible by Lemma 4, using only transfers from that last label. In the paired case do it on one cell of each pair, adding each change and subtracting its reflection. The correction on the mate follows automatically and all other totals at $Q$ are preserved. By (14) the resulting errors are at most $h_r/K^{1000}$.

### 8. Choice of the derivative

This step is needed only for the ordinary version, so the additional classes are present. Put
$$
 d=2p^{b_*}Q_p,\qquad b_*=\max_{r\in\mathcal A} b_r .
$$
A shift by $d$ preserves every $Q_p$ label and active support. On active sites consider all integer Laurent polynomials $R$ divisible by $x^{K-1}$. The values $R(-1)$ form a subgroup of the integers, with positive generator $I$. To see directly that some value is nonzero, a vanishing functional on the kernel of the moments through degree $K-2$ would have to be a polynomial of degree at most $K-2$ on the available sites. The alternating sign cannot be constant on these two progressions with different values and given by such a polynomial.

The rule assigning $(-1)^i\bmod I$ to $V_0(i)$, with $V_0$ the first $K-1$ coordinates of $V$, is well-defined and linear on the integer lattice generated by the active sites. Lift the images of a lattice basis to integers. This gives a rational polynomial $P$ of degree at most $K-2$ satisfying
$$
 P(i)-(-1)^i\in I\mathbb Z\qquad(i\text{ active}).
\tag{19}
$$
No prime other than two and $p$ can divide $I$, by approximating the same integer at that prime on two active progressions of opposite parity. At two, (19) holds in the local sense on every integer since the two parities are available and all strides have binary part two. Apply the $(K-1)$st difference at step one, obtaining $\nu_2(I)\le K-1$.

At $p$ apply (18) with local step one to $P/I$, whose differences within a cell are integral. Thus $f=p^{\lceil\log_p K\rceil}P'/I$ satisfies (12). Choose opposite parity sites above $c$ from the required additional cells. By integration between these sites in coordinate $i=c+p j$ and Lemma 3, their values of $P/I$ differ by a number of cost at most $(\beta-1/p)K+O(\log K)$. Their difference modulo integers is $\pm2/I$. Hence
$$
 dI\le 2^{K+o(K)}p^{(\beta-1/p)K}=o(nD/K^b)
 \qquad\text{for every fixed }b .
\tag{20}
$$
Adding $(1-X^d)R$ to $H$ keeps the required Taylor, frozen and class data and adjusts $H'(-1)$ in all multiples of $dI$. Round to obtain the derivative requirement of (10). For later use, the statement about the prime divisors of $I$ also holds in the paired setting without additional classes. It uses just the two main parities.

### 9. The other primes

We keep the derivative fixed from now on. Continue to write $d=2p^{b_*}Q_p$. The labels at $Q_p$ and all cell memberships are preserved by shifts by $d$. For $\ell\ne p$ introduce the local powers of $\ell$ one step at a time, keeping all other primes' earlier totals.

In the Taylor ring
$$
 \Lambda=\mathbb Z[X,X^{-1}]/x^{K-1}
$$
let $\mathcal Q$ be the additive subgroup spanned by the active monomials. Its index is a power of $p$. At every prime other than two and $p$ one progression suffices for full rank modulo the prime, since the determinant of $K-1$ consecutive columns on that progression in Taylor coordinates is the stride to the power $\binom{K-1}2$, up to sign. This is the binomial Vandermonde determinant. At two, approximate the first $K-1$ nonnegative indices to sufficiently high binary precision from the active sites, preserving all their integral binomial coefficients modulo two. The two main parities allow this. This proves the index assertion.

Suppose the new local size is $\ell m$ over $m$, with $m$ a power of $\ell$ including one. Set $u=d m w'$, where $w'$ is a product of already fixed powers at primes other than $p,\ell$. On every active progression a shift by $u$ cycles the children of a local label modulo $m$, since $u/(d_r m)$ is prime to $\ell$. It preserves all earlier labels. Define
$$
 b_0=\nu_\ell(u),\qquad V_\ell=U_\ell(X^u),\qquad
 E=\ell^{\lceil(K-1)/\phi(\ell^{b_0+1})\rceil}.
$$
For either choice
$$
 Z=E X^i,\qquad
 Z=X^i-X^j\quad(i\equiv j\bmod \ell^{b_0+1}),
\tag{21}
$$
using active indices, there exists an active integer Laurent polynomial $Y$ with $V_\ell Y=Z$ in $\Lambda$.

To prove this, first work in $\Lambda$ without the support condition. For the first choice, modulo $\ell$ the polynomial $V_\ell$ is $(1-X^u)^{\ell-1}$. Its coefficients through degree $\phi(\ell^{b_0+1})-1$ in $x$ are therefore divisible by $\ell$, and its constant coefficient is $\ell$. Inverting $V_\ell/\ell$ as a series, every denominator factor $\ell$ requires at least $\phi(\ell^{b_0+1})$ degrees. Thus $E/V_\ell$ is integral through degree $K-2$. In the second choice $U_\ell(X^{\ell^{b_0}})$ divides $X^i-X^j$ and $V_\ell$, and the remaining factor of $V_\ell$ has value one at one. This proves integral divisibility. Since $V_\ell$ preserves $\mathcal Q$ and has determinant $\ell^{K-1}$ there, the class of $Y$ lies in $\mathcal Q$ after multiplication by $\ell^{K-1}$. The index observation gives the claim.

Write $R=Z-V_\ell Y$. Add to $H$ the correction
$$
 (1-X^u)(\ell-V_\ell) R
     =(1-X^u)\big(\ell Z-V_\ell(\ell Y+R)\big).
\tag{22}
$$
It is supported on active indices and has order at least $K$ at one. The two factors on the left before $R$ vanish at minus one, so the derivative does not change. On the right the term involving $V_\ell$ has the factor $1-X^{\ell u}$ with active quotient. Thus the change on the new labels is precisely the one given by $\ell(1-X^u)Z$.

First round the children on every cell except two main ones of opposite parity, using the second choice of (21). For each desired adjacent transfer in steps of $\ell$ put $i$ at the desired child and $j$ at a compensating site on one of the two main cells. At two use a main cell of the same parity. This makes the congruence possible since that is the only parity restriction on the progression modulo $\ell^{b_0+1}$. Each compensating transfer acts inside a single earlier group. The adjacent transfers generate arbitrary zero-sum changes in these steps. Round all but one child within $\ell$ of the parent average and take the last by the sum. Then round on the two main cells using the first choice in steps of $\ell E$.

In the paired case use two main cells paired by reversal. Apply corrections on one representative of each other cell pair and subtract the reverse of each such correction. The compensating transfers remain in the two chosen main cells. The final rounding there uses one representative and its reversed changes.

At two, $E\le2\cdot2^{K/2}$ since $u$ is even. For $p=3$ we have $E\le\ell\,5^{K/4}$ at every other new prime. For $p=5$ we have $E\le\ell\,7^{K/6}$ at primes at least seven. These follow from the decrease of $\log z/(z-1)$ for $z>1$. At three in the last case, start instead at $m=3$ after §10, giving $E\le3\cdot3^{K/6}$. Since
$$
 3^{1/6}<7^{1/6}<2^{1/2}<5^{1/4}<3^{1/2},
$$
adding the errors over the successive levels, each at most $\ell^2 E$ on the main pair or $\ell^2$ elsewhere, is harmless for (10). On the two main cells even a fixed polynomial in $K$ times the maximum such $E$ is little-oh of $D/K^{1000}$.

### 10. The initial local size three at five

For $p=5$ do this before §9, after fixing $Q_p$ and the derivative. The first size three needs separate treatment since $3^{K/2}$ is too expensive. As $6\mid n$, the alternating profile is zero modulo $X^3-1$. We prescribe zero there for $H$ too.

Divide the total of every active progression among the three original labels modulo three within two of its average. These labels give all three local labels since the stride is prime to three. With the frozen changes included, this gives discrepancy at most $K^{30110}$ on any label from zero, using total sum zero. Make the total zero by changing one main progression with zero net change of its count. In the paired case first pair the rounding choices by negative reversal. Correct the two exchanged original labels by moving the needed amount on one main progression from the fixed label to one of them, including the negative reversed move on the mate. The fixed label remains correct.

The derivative at minus one modulo three is determined by these signed totals together with the cell parities. For the ordinary version impose agreement with the old derivative. A unit transfer from original label zero to one on a main progression and the opposite transfer on a main one of the other parity changes the derivative by $\pm2$ modulo three. At most two corrections suffice. For the paired version the derivative condition follows from the totals and symmetry. The resulting errors from the averages are bounded by $K^{30112}$ on the main cells and two on the others.

Take an active Laurent polynomial $Z$ such that $(1-X^d)Z$ makes exactly the prescribed changes to these totals. It exists since the shift by $d$ cycles the three labels in every cell. The derivative condition gives $3\mid Z(-1)$. We claim we can choose an active $Y$ so that
$$
 VY=Z\text{ in }\Lambda,\qquad 3Y(-1)=Z(-1),
 \qquad V=U_3(X^d).
\tag{23}
$$
Indeed, twice $(1-X^d)Z$ is a multiple of $x^K$ on the three-cycle by the Taylor condition for $A-2H$ and the old and new totals. Thus
$$
 2(1-X^d)Z=x^K I_1+(1-X^3)I_2
$$
for integral Laurent polynomials $I_1,I_2$. Divide by $x$ and reduce modulo $x^{K-1}$. Since $2d$ is a unit at three, $Z$ is divisible there by $U_3(X)$ and hence by $V$, because $V/U_3(X)$ is a polynomial with value one at one. The inverse of $V$ costs no denominator at any other prime. Use the same index argument as for (21) to get the first equality of (23) on active support. The discrepancy $Z(-1)-3Y(-1)$ is a multiple of $I$ in §8 and divisible by three. As $3\nmid I$, its third is also a multiple of $I$. Adding a suitable active polynomial of order at least $K-1$ to $Y$ proves (23).

Now use $(1-X^d)(Z-VY)$, which preserves the Taylor condition, the derivative and all earlier labels. This proves the transfer in the ordinary version. In the paired case, the same correction before pairing is available. Subtract its reverse, producing twice the prescribed change. An odd multiple of the requested change can be made with pairing using (21)–(22) at $\ell=3,m=1$ on representative cells in steps of $3E$. Combine these two multiples integrally. This gives the required paired change.

### 11. Compressing the integral lift

At this point all requirements through (11) hold, without any bound on the number, locations or size of the active coefficients. On each active progression write the polynomial in $Y=X^{d_r}$ after removing the initial monomial $X^r$. Reduce its Laurent polynomial modulo
$$
 (1-Y)^K\prod_{\ell\le B}(1-Y^{Q_\ell}),
\tag{24}
$$
where products or lists indexed by $\ell$ use primes. The degree is at most $K+B^2$ and both ends are units, so a representative exists on the first $K+B^2$ local sites. This preserves the local totals, moments through degree $K-1$ and the first derivative at minus one since $d_r$ is even and $K\ge2$. In the paired version compress representatives and use their mates in grade $n-1$. All these sites fit in $[0,n)$ by (1), (9). The number of active coefficients is below $K^{12}$.

On these fixed positions prescribe as equalities the resulting local sums, cell totals, derivative and ordinary moments, retaining sign pairing if required. They are integral linear equations with entries and right sides of at most $O(K^2)$ bits. This follows for the totals and derivative from (10), for the moments from $A/2$, and for the frozen coefficients from their actual positions. Their row and column counts are $O(K^9)$. They have an integer solution. To bound one, take a maximal independent set of columns and an invertible square minor there of determinant $b$ in absolute value. Reduce all other coordinates to the range $0,\ldots,b-1$ by integer dependencies with the chosen columns, using Cramer's rule. Solve for the chosen coordinates. Even the factorial estimate on minors gives fewer than $K^{20}$ bits per coordinate for large $K$. This also works when using only independent paired variables. The zero-rank case uses all zero coordinates. This proves necessity of the certificate.

### 12. Real signed means

Suppose now that the certificate is supplied. We construct real numbers $w_i$ on $[0,n)$ and zero elsewhere. They will agree with the signed changes at all frozen sites and have the same ordinary moments through degree $K-1$, derivative at minus one, and cell and local totals as the lift $H$. Write $m_r$ for the segment size of an active cell. On it we require
$$
 w_i=(-1)^i t_i,\qquad
 \frac{h_r}{2m_r}\le t_i\le \frac{2h_r}{m_r}.
\tag{25}
$$
In (4), $h_r\le L=O(D)$ and $m_r\ge n2^{-o(K)}$, so the upper bound tends to zero uniformly.

On each cell start with its constant signed average $H_r^*/m_r$. Correct its character sums at the distinct nonzero frequencies $u/Q_\ell$ modulo one with $0<u<Q_\ell$, preserving the total. These are characters in local coordinate $j$. Their number is at most $K^2$. The desired sums are specified by (10), and the starting errors are at most $2K h_r/K^{1000}$ for large $K$, using the incomplete last period. Use the characters and the constant as a basis of corrections on the segment. Their Gram matrix with inner product normalized by $m_r$ is the identity up to entrywise $O(K^2/m_r)$ by summing periods. Hence its inverse has bounded operator norm. We obtain a real correction of sup norm at most $K^{-990}h_r/m_r$ by conjugate symmetry and the dimension bound.

Use shifted Legendre polynomials $P_b$ orthonormal on $[0,1]$ for $1\le b<K$, with $P_1(y)=\sqrt3(2y-1)$. Their sup norms are at most $2K$ and their first derivatives have sup norms at most $4K^3$ by the interval bound before normalization and Markov's inequality. On any progression segment covering the length interval in steps $d'$ the sum of $P_b(i/n)$ differs from its size times the integral by $O(K^3)$, by rectangular sums and the two ends. This applies also on splitting a cell by local residues, with steps $d_r Q_\ell$. Products of two polynomials have the same assertion with $O(K^4)$.

The positive-degree sums against $P_b(i/n)$ for the current means are therefore bounded by $K^{30120}$. Indeed the number of cells is at most $K^7$, each active function is a sum of at most $1+K^2$ individual periodic terms of bounded amplitude and period at most $K$ in local indices, and at most $K^{30107}$ frozen changes contribute. This also applies to the sum against $(-1)^iP_1(i/n)$ since each cell has fixed parity. The desired ordinary sums are those of $A/2$, of size $O(K^3)$ by summation by parts. The desired alternating-linear sum is bounded by
$$
 \sqrt3\left(\frac{L}{n}+\frac{2D}{K^{1000}}\right)
\tag{26}
$$
by $H(-1)=L$ and the derivative test in (10).

Correct on the two main cells of opposite parity used in §9, or any two such main cells. On the first correct the ordinary sums in degrees two and above, keeping them fixed on the other. The ordinary and alternating linear requirements specify the two linear corrections in the two cells, by a matrix of determinant of absolute value two. In each cell use the earlier Gram calculation adding the $P_b(i/n)$, preserving all the characters and the total. By the rectangular estimates the entrywise error from identity is $O(K^5/m_r)$. Thus the further sup norm required there is at most
$$
 O(K^6)(K^{30120}+D/K^{1000})/m_r=o(h_r/m_r).
$$
This proves (25). For paired data take the average with the negative reverse. This keeps all required sums by polynomial substitution, the matching paired data and the derivative relation, and gives $w_i=-w_{n-1-i}$.

### 13. Small residues on one cell

The following proof takes account of the possibility of cells shorter than $2^K$ by more than a polynomial factor. All logarithms in the estimates on frequencies are natural unless indicated.

**Lemma 5.** Suppose $m\ge 2^{K-o(K)}$, and $P$ is a real polynomial of degree below $K$ in $j$. Suppose on an interval of $m$ consecutive integers
$$
 a_j=P(j)+g_j,\qquad g_j\in\mathbb Z,\qquad |a_j|\le K^{-10000}.
\tag{27}
$$
For large $K$ the row extends to all integers, preserving its congruence with $P$ modulo one. It has the form of a polynomial of degree below $K$, terms of prime-power periods at most $B$, and possibly a term $c_1(-1)^j j$.

**Proof.** Put $R=K^6$. There is an integer polynomial $C$ of degree at most $R$ with coefficients in $\{-1,0,1\}$, unit ends and order at least $K$ at one. Indeed compare all subsets of $[0,R]$ by sums of the powers through $K-1$. There are at most $(R+2)^{K(K+1)}<2^{R+1}$ lists. Subtract two indicators with the same list and remove initial zeros.

Let $S_0$ denote forward shift. Each $C(S_0^b)a$ for positive $b$ vanishes wherever it fits, by integrality and (27). Extend by the unit-ended recurrence at $b=1$. The difference from $P$ remains integral in both directions. For $1\le b\le R+1$, the row $C(S_0^b)a$ satisfies the same recurrence and vanishes on at least $R$ consecutive sites, so vanishes everywhere. Every common root of the polynomials $C(X^b)$ is nonzero and repeats a power among the first $R+1$. Thus its order is at most $R$. By taking the greatest common divisor in the shift we have
$$
 g_j=\sum_{e\le R}\ \sum_{\zeta\ \mathrm{primitive\ of\ order}\ e}
                  \zeta^j P_\zeta(j).
\tag{28}
$$
This follows by decomposition over relatively prime factors and ordinary differences after removing the chosen frequency. Each degree plus one is at most $R$. The coefficients in (28) lie in the common cyclotomic field by solving on consecutive sites. Conjugate roots have conjugate coefficients since $g$ is integral. Write $u_e$ for the degree plus one at order $e$, zero if absent, increasing $u_1$ to at least $K$. In the rest of the lemma subscripts $e$ on the multiplicities refer to orders in (28).

For any present order except $e=1$ with $u_1=K$ put $h=u_e-1$ and let $\gamma_\zeta$ be $h!$ times the leading coefficient. This leading coefficient is unchanged for the corresponding term of $a$. To isolate it, for each $l\le R$ average the shifts $0\le i<el$ with coefficients $\zeta^{-i}/(el)$, repeating each average $R$ times. At any frequency of order $l$ other than $\zeta$ the average lowers the degree until the term disappears. At $\zeta$ it preserves the leading coefficient. The norm on the available interval cannot increase and the total lost length is at most $R^4$. Divide out $\zeta^j$ and for $h>0$ take $h$ differences at stride $\lfloor m/(2h)\rfloor$. At all conjugates
$$
 |\gamma_\zeta|\le K^{-10000}(6\max(1,h)/m)^h .
\tag{29}
$$
Apply the product of $\Phi_l(S_0)^{u_l}$ with a single $S_0-\zeta$ removed to $g$ at zero, using the cyclotomic polynomials. Thus
$$
 \zeta^h\gamma_\zeta\Phi'_e(\zeta)^{u_e}
             \prod_{l\ne e}\Phi_l(\zeta)^{u_l}
\tag{30}
$$
is a nonzero algebraic integer.

### 14. Which frequencies remain

In (30), $\Phi'_e(\zeta)$ divides $e\zeta^{e-1}$ in the algebraic integers. The product of magnitudes of $\Phi_l(\zeta)$ over primitive $\zeta$ of order $e\ne l$ is one unless the larger order is the smaller times a positive power of some prime $p'$, in which case it is $p'^{\phi(\min(l,e))}$ by the cyclotomic resultant formula. Indeed one can multiply over quotients of pairs of primitive roots. Only prime-power quotients contribute nonunits. The components away from that prime must agree. The two remaining parts have different orders and the quotient has the larger prime-power order. Counting pairs with agreed component gives $\phi(\min(l,e))$ full sets at that order, by invariance under unit powers.

Call such $l$ neighbors of $e$. Give a smaller neighbor weight $\log p'$ and a larger one $\phi(e)\log p'/\phi(l)$. These weights $w_{el}$ have sum at most $30\log K$. Smaller neighbors cost at most $\log e$. For larger ones sum $2\log p'/p'^i$ through $p'^i\le R$, using $\lfloor R/p'^i\rfloor\ge R/(2p'^i)$ in $\log(R!)$.

Put $v_e=\phi(e)u_e$. Take norms of (30), using (29), to get
$$
 h\log m+10000\log K
   \le 15 u_e\log K+\phi(e)^{-1}\sum_{l\sim e} w_{el}v_l .
\tag{31}
$$
If the maximum positive $v_e$ occurred at a tested entry, the right side would be at most $45u_e\log K$, impossible since $\log m\ge K/2$ eventually. Thus $u_1=K$ and all $v_e\le K$. A second use for each present $e>1$ gives
$$
 (u_e-1)\phi(e)\le100\log K,\qquad
 \phi(e)\le K/300 .
\tag{32}
$$
For the first inequality when $h>0$ absorb $15u_e\log K\le30h\log K$ into $h\log m$ with at least $0.4hK$ left. For the second, absorb the part $15h\log K$ and retain the constant term on both sides.

If a mixed order is present take the largest. It has no larger neighbor present and no neighbor one. By (32) the smaller neighbors contribute in (31) at most
$$
 \log e+\frac{100\log K}{\phi(e)}\log e\le 206\log K .
$$
Here $\log e/\phi(e)\le2$, for example by $\phi(e)\ge\sqrt{e/2}$ from its prime factors. This contradicts (31). For a prime power, smaller neighbors except one have the same bound, and larger ones now belong to that same prime tower. Their total contribution is at most $206\log K$ by (32), since their number times the prime logarithm is at most $\log R$ and the sum of the ratios of the smaller to the larger totients is at most one. More explicitly the excess over $\log R$ is at most $100\log K\log p'/((p'-1)\phi(e))$.

The contribution from one is $K\log p'/\phi(e)$. Thus $h\ge2$ is impossible. For $h=1$ only $e=2$ can remain since $\log m\ge K\log 2-o(K)$ and all the other rates are at most $(\log 3)/2$. For any prime power still present, (31) implies
$$
 9500\log K\le K\log p'/\phi(e).
$$
Consequently $e\le 2\phi(e)\le 12K/9500<B$. This proves Lemma 5.

### 15. Denominators of relative coefficients

We need to compare (27) across cells. For a common polynomial $P(i)$ of degree below $K$, let its centered representatives on each active cell satisfy (27). Extend as in Lemma 5, writing $a(i)$ for the resulting row on active indices of the entire integer line. On the cell $r$ the local variable is $j=(i-r)/d_r$. We claim that on this union the row has the form
$$
 a(i)=P_*(i)+\gamma(-1)^i i + b_r(j),
\tag{33}
$$
where $P_*$ has degree below $K$ and $b_r$ is a sum of a constant and periodic functions with periods among the $Q_\ell$. In particular the possible term at two in the local coordinate must be treated before comparing the two global parities.

We use the following auxiliary calculation. Put $D_0=2p^{b_*}$ with $b_*$ as in §8, and let $d'$ be $D_0$ or $2D_0$. Suppose a real polynomial $C$ of degree below $K$ is congruent modulo one on each active cell to a constant on each of its classes of step $d'$. Thus $\Delta_{d'} C$ is integer-valued on the active sites, where $\Delta_b$ is forward difference of step $b$. Differences between any two values of $C$ at integers are rational. Indeed the restriction of $\Delta_{d'} C$ to one cell shows it is a rational polynomial, so all nonconstant coefficients of $C$ are rational by triangularity.

At $p$, apply the finite logarithm (18) in the original coordinate. It follows that $d' p^{\lceil\log_p K\rceil} C'$ is integral at $p$ on active sites, since they are closed under translation by $d'$. Using Lemma 3 on this polynomial and integrating gives, for differences of values of $C$, denominator cost at most
$$
 \beta K+O(\log K+b_*)=\beta K+o(K)
\tag{34}
$$
at $p$. At every prime other than two and $p$ the difference polynomial $\Delta_{d'} C$ is integral everywhere locally by one cell. Since $d'$ is a unit there, every difference of values of $C$ is integral locally as well.

At two, $\Delta_{d'} C$ is again integral everywhere locally, since the main cells give both parities. Thus some odd integer times $C$, after subtracting its constant term, is congruent modulo one on all integers to a cycle of size $d'$. To see this clear the odd denominators of the binomial coefficients of the difference polynomial, meaning its coefficients in the binomial basis. They are integral at two by successive differences. The $K$th cyclic differences of this cycle of rational representatives are integral. At a nonidentity root $\zeta$ of order dividing $d'$, its evaluation multiplied by $(1-\zeta)^K$ is therefore an algebraic integer. At a root of order two or four the cost at two of clearing the factor is $K$ or $\lceil K/2\rceil$, respectively. At any other such root $1-\zeta$ has odd norm, by the formula for $\Phi_l(1)$.

In the Fourier inversion for the difference between two entries, the constant term cancels, and for equal parities the term at minus one cancels too. After the indicated clearing the contributions from conjugate roots sum to rational numbers integral at two, before the division by $d'$. This gives sufficient bounds on the cost at two.
$$
 \begin{array}{c|c}
 \text{pair of sites}&\text{cost}\\\hline
 \text{arbitrary}& K+2\\
 \text{same parity},\quad d'=2D_0& \lceil K/2\rceil+2\\
 \text{same parity},\quad d'=D_0& 1 .
 \end{array}
\tag{35}
$$

### 16. Comparing the polynomials

Split each active cell temporarily by the parity of $j$. Lemma 5 gives a polynomial in the original variable $i$ of degree below $K$ on each resulting piece, plus the listed periodic terms. The polynomials may be chosen so that the two pieces of the same cell differ by at most a linear polynomial. Use
$$
 J=\mathop{\rm lcm}(1,\ldots,B),\qquad U=2D_0J,\qquad
 \log_2 U\le 0.01K
\tag{36}
$$
for large $K$. For the estimate $\log_2 J\le3B$ use the central binomial coefficients. Each prime power strictly between $\lceil B/2\rceil$ and $B$, including $B$ if it is a prime power, contributes its prime to $\binom{B}{\lfloor B/2\rfloor}$ by the factorial formula. Iterate with the upper half rounded up. Also $\log_2 D_0=o(K)$.

Suppose first there is a largest degree $l\ge2$ of disagreement. Fix a reference piece with polynomial $P_0$. For any piece with polynomial $P_b$ use
$$
 C=\Delta_U^l(P-P_0),\qquad C(i)\equiv c_b=\Delta_U^l(P_b-P_0)\pmod1
\tag{37}
$$
on the entire piece. Its periodic functions disappear and $c_b$ is a constant since higher coefficients agree. We have the auxiliary calculation of §15 with $d'=2D_0$.

On any one step-$U$ grid of a piece, the row is its polynomial plus a constant. The grid in $[0,n)$ has every point of the real interval $[0,n-1]$ within $U$ of it. Markov's inequality bounds the derivative of the polynomial with that constant added by $2K^2/(n-1)$ times its supremum on the interval. Its real supremum is consequently at most twice its grid supremum. Take $l$ differences of two such polynomials starting at a common argument zero with stride $\lfloor n/(3l)\rfloor$. The leading difference scales exactly since the difference in the two polynomials has degree at most $l$. Thus for any two pieces
$$
 |c_b-c_{b'}|\le4(8lU/n)^l .
\tag{38}
$$
In (34)–(35) the combined log denominator to base two is at most $(1+0.93+o(1))K$. By (36), (38) is smaller than the inverse of that bound on the denominator, even at $l=2$. Hence all these differences vanish. This contradicts disagreement.

Now use $l=1$. Compare first the two local parities on one cell. The corresponding difference of constants has no odd denominator. Indeed $C$ is constant modulo one on each of these two pieces and hence in particular on progressions of step $2d_r$ within them. Differences of $C$ on the whole cell are integral at every odd prime other than $p$ by §15. At $p$ approximate an index on one piece by indices on the other, since adding an even multiple of $d_r$ can approximate any multiple of $d_r$ at $p$. The second line of (35) and (38) now force equality. Thus the slopes coincide on both pieces of every cell. Absorb remaining local constants in the periodic terms.

Apply (37) again with $l=1$ and now $d'=D_0$. For cells of equal global parity, combine (34) with the last line of (35). The bound (38) again forces equality of slopes. This proves (33).

In particular for the means of §12 and the supplied lift,
$$
 \sum_{i\text{ active}} a(i)(w_i-H_i)=0 .
\tag{39}
$$
The sum runs over the integer line. For the polynomial part use the moment equations, for the alternating linear part the derivative, and for the remaining terms use (10) and the equalities imposed on the means.

### 17. Realization on the active cells

For the ordinary version choose independent bits with probabilities $t_i$ on active sites in $[0,n)$, and use the given frozen bits. In the paired version choose independently only on the active first half, imposing equal bits on the other half. Let $Z_i$ be each bit times $(-1)^i$, extended by zero. We require its moments through degree $K-1$ and its signed sums on active cells to agree with those of $H$. This enforces the primary data and the alternating total as well.

Let $m_0$ denote the number of active cells and put
$$
 M=2^{(K+2)\lceil\log_2(2n)\rceil},\qquad
 V_1=1+(K+m_0)\log M .
$$
Equality modulo $M$ suffices by the specified totals, since the moments of $H$ equal those of $A/2$. By character orthogonality the success probability is the average, over $M^{K+m_0}$ choices of the parameters, of
$$
 \mathbb E\exp\left(2\pi\mathrm i\sum_{i\text{ active}}
       (P(i)+u_r/M)(Z_i-H_i)\right),
 \quad P(i)=\frac1M\sum_{b=0}^{K-1} c_b i^b ,
\tag{40}
$$
with all $c_b,u_r$ taken modulo $M$. The indices include the exterior coefficients of $H$.

Let $\mathcal I$ consist of the independent active indices inside the length interval. In the ordinary version use $P(i)+u_r/M$. In the paired version use its difference with the value at the mate $n-1-i$, since the mate terms have opposite signs in $Z-H$. In either case we have a polynomial of degree below $K$ plus a possibly different constant on each active cell. Let $a(i)$ be the centered residue of this expression modulo one and put
$$
 V_0=\sum_{i\in\mathcal I} t_i(1-t_i)a(i)^2 .
$$
The squared magnitude of a single factor in (40) is $1-4t_i(1-t_i)\sin^2(\pi a(i))$. Therefore the magnitude of (40) is at most $\exp(-8V_0)$. Before the averaging division the total magnitude for $V_0>V_1$ is below $1/2$.

For $V_0\le V_1$ the weighted sum of squares over all active sites in $[0,n)$ is at most $2V_1$, using (25) and pairing. Fix a cell and any one starting site on it. Use the stencil $C$ of Lemma 5 in the longer direction in local indices at each stride up to $\lfloor(m_r-1)/(2R)\rfloor$. The result is integral because the polynomial and the cell constant are killed. The initial coefficient is a unit. Thus the distance to an integer at the starting site is at most the sum of magnitudes at the other sites. Square by Cauchy's inequality and add over strides. Each other site can occur at most $R$ times. Using $t_i(1-t_i)\ge h_r/(4m_r)$ gives
$$
 \max_{i\in r\cap[0,n)} |a(i)|^2\le
          32 R^3 V_1/h_r .
\tag{41}
$$
Since $m_0\le K^7$ and $R=K^6$, we have $V_1\le K^{10}$ and (27) holds, with $V_1\max|a(i)|=o(1)$.

A separate constant in each cell in (40) makes no difference to Lemma 5 or the proof of (33), since (37) takes at least one difference of step $U$. Extend the row to all active indices as in §§13–16. In the paired case the extension is antisymmetric on the entire line. Indeed it is so in the length interval since there are no ties at one half. On a step-$U$ grid in any cell, the sum of the two values under reversal is a polynomial of degree below $K$, zero at more than $K$ consecutive grid points. This proves the assertion.

The differences $Z_i-H_i$ are integral, so we may use the extended residue in (40). In the paired case use the representative indices $i<n/2$ including all negative indices in active cells. In either version replace $H_i$ by $w_i$ using (39), since in the paired case the two half sums in (39) are equal. Now (40) becomes exactly
$$
 \prod_{i\in\mathcal I}\mathbb E
          \exp\big(2\pi\mathrm i\,a(i)(Z_i-w_i)\big).
\tag{42}
$$
Each factor has real part greater than $1/2$ for large $K$. By centering and the cubic sine error its imaginary part has absolute value at most $60t_i(1-t_i)|a(i)|^3$. Thus the sum of the absolute arguments is at most $120V_1\max|a(i)|=o(1)$. Every product in this range has positive real part. Since the zero character contributes one, success has probability greater than $1/(2M^{K+m_0})$.

The signed changes produce the required signs $A-2Z$. In the ordinary version the chance of any specified reflection is at most $\exp(-c_0 D)$ for an absolute $c_0>0$. Indeed use a single main progression and condition on all the sites of opposite parity. Every site of that progression must take a prescribed bit, so the bound follows from (25) and $h_r\ge D/4$. The reflection probability is therefore negligible compared with the lower bound on success. This gives a word with neither reflection. This proves Theorem 2.

### 18. The case without a zero

We include the direct argument at $w=8$ for the ordinary version, also when (3) fails. We reserve one change in the present partition.

Here $5D\equiv1\bmod T$ by repeated squaring. Thus $g=n-N-8D$ has $5g\equiv-8\bmod T$ and $|g|>10$ for large $T$. Necessity of $g\ge0$ follows by (6) and (8). When $g>0$ take $S/D=(-4,1,1,1,1)$ as in (8). After the shift of labels its evaluation at a primitive fifth root is $-5D$, so it is a cyclic multiple of $x^K$ by lifting the quotient at that root and using zero sum. It has the required parity.

At each primary label let $C_j=(A_j-S_j)/2$, and select the main cell of sign $\epsilon_j=\operatorname{sign}(C_j)$ for $|C_j|$ changes. Both parities occur and all these counts exceed $D/4$. We have
$$
 b=\left(L-\sum_j |C_j|\right)/2\ge 1
$$
extra pairs of changes to place, since $\sum C_j=0$, $L$ is even and $\sum_j|A_j-S_j|\le8D+5$. Put one extra pair over one specified label and all remaining pairs over another. Choose actual changes arbitrarily on those progressions in the length interval, which is long enough by (4). On the cell opposite the first chosen main cell place its only change at the very first site $i_0$.

Refine as in §6, keeping that single change frozen and all five main progressions active. The bounds of Lemma 3 now apply with $\beta=1/4$ by distributing interpolation sites equally on the five main classes. We need an initial integral lift with (10)'s Taylor condition. Call the signed changes just chosen $H_0'$. In the Taylor ring modulo $x^K$ the class of $A/2$ is integral by (1). We show that its difference from $H_0'$ is an integral multiple of $1-X^{10}$ there.

Indeed write $A=2U+x^K G$ with integral polynomials and $G(1)$ odd, since $A$ modulo two has order exactly $K$. Write $D_0'=U-H_0'$. This has value zero at one and
$$
 2D_0'(-1)=N(1-G(-1)).
$$
Thus $2^K\mid D_0'(-1)$. Also $2D_0'$ is a cyclic multiple of $x^K$ at five. We can remove the factor two since the quotient of sum-zero cycles by the multiples of $x^K$ has order $5^{K-1}$. In fact multiplication by $x$ maps all integral cycles onto the sum-zero cycles, on which its determinant has absolute value five by the nonidentity evaluations.

Divide by $x$ and work modulo $x^{K-1}$. The factorization of $U_{10}$ is $(1+X)U_5(X)U_5(-X)$. The last factor is a unit since $U_5(-1)=1$, and the first two are comaximal. Divisibility of $D_0'/x$ by the first follows at minus one since $2^{K-1}$ divides its value there. Divisibility by $U_5$ follows from the cyclic condition on cancelling $x$. This proves the claimed lift criterion.

Represent the resulting multiplier on just the five main progressions. They span the full integral Taylor ring by the index argument in §9, now also at five by approximation from all five primary residues. Therefore a correction by $1-X^{10}$ times this representative fixes the Taylor data without changing any cell totals or frozen sites. Round the local labels at $Q_5$ as in §7.

The derivative choice in §8 needs a modification. Keep its $d,I$ and work modulo $x^{K-1}$. We have $2^{K-1}\mid I$ by ordinary evaluation and $\nu_2(I)\le K-1$ as before. Also
$$
 I=2^{K-1}I_5,\qquad
 I_5\text{ a power of five},\qquad \log_5 I_5\le K/4+o(K).
$$
For the last inequality use (19), the derivative argument and the global coefficient bound at $\beta=1/4$, integrating between any active sites of opposite parities. The other prime exclusions in §8 still apply.

Move the frozen change from $i_0$ to $i_0+ds'$ with $0\le s'<I_5$, which fits by the last bound. This is a correction $(1-X^d)R_0$, where
$$
 R_0=-(-1)^{i_0}X^{i_0}\sum_{l=0}^{s'-1} X^{dl}.
$$
Choose an active polynomial $R$ with $R+R_0$ divisible by $x^{K-1}$, by the full Taylor span. Its value after addition is divisible by $2^{K-1}$ and satisfies
$$
 (R+R_0)(-1)\equiv-2s'\pmod{I_5}.
$$
To see this use (19). At every exponent of $R_0$, $P$ agrees modulo $I_5$ at five with the opposite of the site's parity sign by approximating from the corresponding main cell. Pairing $P$ with $R+R_0$ gives zero by Taylor vanishing. Thus $R(-1)$ agrees with $R_0(-1)=-s'$ modulo $I_5$, as claimed.

The value is adjustable in steps of $I$ by the definition of the subgroup. Consequently the combined correction $(1-X^d)(R+R_0)$ allows all multiples of $d\,2^{K-1}$ for the derivative by choice of $s'$ and the active correction. Round as in §8. The local totals at $Q_5$ stay fixed, and the one changed frozen site remains a valid choice. Continue by §§9–17. The only other use of additional classes was the coefficient bound of Lemma 3, which holds with the improved $\beta$. This proves the asymmetric assertion and completes Theorem 1.

## Part D. Distribution of changes at endpoints

### 1. Signs and changes

Let
$$
 F(X)=\sum_{j=0}^{n-1}f_jX^j,\qquad f_j\in\{-1,1\},\qquad (1-X)^k\mid F .
\tag{1}
$$
This means order at least $k$ at one, or equivalently $\sum_j f_j P(j)=0$ for every rational polynomial of degree below $k$. Indeed the first $k$ Taylor coefficients use the binomial polynomials. We take $n>k\ge2$.

Comparison with alternation is useful when $F(-1)$ is close to its largest possible magnitude. After a choice of overall sign, the number of differences from $(-1)^j$ is $(n-|F(-1)|)/2$. Comparing class sums can locate many of the differences. For example, on a progression of odd step, the alternating pattern has signed sum of absolute value at most one. A prescribed signed sum of magnitude $m$ therefore requires at least $(m-1)/2$ changes there. See Buhler, Golan, Pratt and Wagon and the Equipow comparison by Astra for the length problem and this use of alternation.

A class with signed sum zero can still require many changes. For an example let
$$
 k=2\cdot3^b+1,\qquad n=2^k,\qquad b\ge2 .
\tag{2}
$$
There is an exact witness $\prod_{i=0}^{k-1}(1-X^{2^i})$ by uniqueness of binary expansion. Its reversal has the opposite sign, so its sum in the fixed class $2\bmod3$ is zero. Indeed $n\equiv2\bmod3$. This class has even size and an alternating pattern would give the same sum.

**Theorem 1.** At (2) every word in (1) must differ from each choice of alternating pattern in the class $2\bmod3$ at least
$$
 h+1,\qquad
 h=\left\lfloor\frac{k-6-2b}{6}\right\rfloor
\tag{3}
$$
times. Round the bound up to the next even integer if necessary. At $b=4$ the bound is 26. In particular the bound is $k/6-O(\log k)$.

We prove this in §7. The method is a necessary test, also for signs with an imposed reflection. We first give an endpoint calculation for arbitrary interval size $M$. Its use in (1) will allow comparison on any individual class of prime-power step. The asymptotic result in §9 concerns lengths much closer to the decision boundary than the test family (2).

### 2. A rectangular matrix

Write $\nu=\nu_p$ for the exponent at a prime $p$, with $\nu(0)=+\infty$. Integrality at $p$ permits rational denominators prime to $p$. Let $M>h\ge0$ be integers, and $\sigma=1$ or $-1$. Use the pairing
$$
 S(P)=\sum_{j=0}^{M-1}\sigma^j P(j),\qquad
 G_{a,b}=S\left(\binom{\cdot}{a}\binom{\cdot}{b}\right),
 \quad 0\le a\le h+1,\quad 0\le b\le h .
\tag{4}
$$
The dot is the variable of the polynomial. A polynomial is called integral-valued here if its values on the integers are integral at $p$. This is equivalent to integrality at $p$ of all its coefficients in the binomial basis, by finite differences. Call such a polynomial primitive if at least one of these coefficients is a unit. On **every** $h+1$ consecutive integers a primitive polynomial of degree at most $h$ has a unit value, by the same test and translation back.

Let
$$
 A=\max\big(\{0\}\cup
 \{\nu(M-t): |t|\le h,\quad
      \sigma=1\ \text{or}\ p=2\ \text{or}\ M-t\ \text{even}\}\big).
\tag{5}
$$
The offsets $t$ are integers. The parity requirement matters for alternating signs at odd primes.

**Theorem 2.** Suppose $P$ is integral-valued and primitive of degree at most $h$ and for an integer $a\ge1$
$$
 S(PQ)\equiv0\pmod{p^a}
 \quad\text{for all integral-valued }Q,\quad\deg Q\le h+1.
\tag{6}
$$
Let $u$ be the first $i\ge0$ with $P(i)$ a unit, and $v$ the first $i\ge0$ with $P(M+i)$ a unit. Then
$$
 M\equiv u-v\bmod p^a,\qquad a\le A .
\tag{7}
$$
If $\sigma=-1$, $p$ is odd and $p^a>h$, then $M-u+v$ is even.

The matrix $G$ has full column rank. Denote the $p$-valuations of its Smith factors in ascending order by $e_0,\ldots,e_h$. The largest is precisely the maximum $a$ for which (6) is possible, including the trivial exponent zero. This follows by the invertible row and column transformations over the local ring in the Smith normal form. The rank assertion already follows from (7), since a rational null vector can be scaled to be primitive.

For a matching lower estimate put
$$
 d=\begin{cases}
 \lfloor\log_p(2h+2)\rfloor & \sigma=1,\\
 \lfloor\log_p(h+1)\rfloor & \sigma=-1,\ p>2,\\
 1+\lfloor\log_2(2h+2)\rfloor & \sigma=-1,\ p=2.
 \end{cases}
\tag{8}
$$

**Theorem 3.** We have
$$
 A-d\le e_h\le A .
\tag{9}
$$
If $A>d$, take $t$ attaining (5). Exactly $|t|$ of the exponents are zero and every other exponent lies in $[A-d,A]$. In particular this determines the entire local Smith form for alternating signs at odd $p>h+1$, and for constant signs at $p>2h+2$. If $A=0$, all exponents vanish at any prime.

Moment matrices over integers are often approached through orthogonal polynomials (Miller and Stanton). The extra testing row in (4) allows an argument that does not require the evaluation of a determinant.

### 3. The two endpoints

Use the operator $\theta=z\,d/dz$ on formal power series. Work first modulo $p^a$. For each positive integer $l$ and $e=0,1$ put
$$
 g(i)=i^eP(i)P(i-l).
$$
By (6) we have $S(g)=S(g(\cdot+l))=0$ in this ring. Subtract the second sum with factor $\sigma^l$ from the first. The resulting identity is
$$
 \sum_{i=0}^{l-1}\sigma^i g(i)
   =\sigma^M\sum_{i=0}^{l-1}\sigma^i g(M+i).
\tag{10}
$$
This holds also for $l>M$ by cancellation of the part added on both sides. Negative arguments of $P$ are allowed.

Introduce four series, for $r=0,M$,
$$
 C_r(z)=\sum_{i\ge0}\sigma^iP(r+i)z^i,\qquad
 D_r(z)=\sum_{j\ge1}P(r-j)z^j .
$$
The coefficient of $z^l$ in the following identities is (10) in the two cases.
$$
 C_0 D_0=\sigma^M C_M D_M,\qquad
 (\theta C_0)D_0=\sigma^M(\theta C_M+M C_M)D_M.
\tag{11}
$$
The constant terms in (11) are zero. Each series has a unit coefficient because there are $h+1$ consecutive sites in each direction.

In the ring of formal Laurent series with coefficients modulo $p^a$, every one of these four series is invertible. To see this, split the series at the first unit coefficient, at index $j$. Write it as $z^j U(1+J)$, where $U$ is the tail starting at $j$, translated to index zero, and $J$ is the earlier part divided by $z^j U$. Then $U$ is invertible as a power series, and $J$ has coefficients divisible by $p$ and only finitely many negative exponents. Thus $J^a=0$.

For such a series $C$ the constant term satisfies
$$
 [z^0]\frac{\theta C}{C}=j \pmod{p^a}.
\tag{12}
$$
Indeed the $U$ term gives zero, and the contribution from $1+J$ is a finite sum of signed terms $J^m\theta J$. Each has constant term zero. Lift $J$ coefficientwise to the rationals integral at $p$ and observe that $(m+1)J^m\theta J=\theta(J^{m+1})$ has zero constant term there. This uses characteristic zero before reducing and includes $p\mid m+1$.

Divide the second identity of (11) by the first. By (12) the difference of the two constant terms gives $u-v=M$ modulo $p^a$. This proves the first assertion of (7).

### 4. Parity and the lower estimate

Take $\sigma=-1$ and $p$ odd. If $p^a\le h$ one can represent $M$ modulo $2p^a$ by an integer of absolute value at most $h$, sufficient for (5). Otherwise put $t=u-v$. Modulo $p$, the sequence $P(i)$ has period $p^a$ since $p^a>h$. This follows on each binomial polynomial by multiplying $(1+X)^i$ by $(1+X)^{p^a}\equiv1+X^{p^a}$ over the field, including for negative $i$ by power series expansion. Hence $P(M+i)\equiv P(t+i)$ modulo $p$ for all $i$.

If $t\ge0$, the values on $[0,t)$ vanish modulo $p$ by $t\le u$. If $t<0$, the values on $[t,0)$ vanish modulo $p$ by $-t\le v$ and the shift just proved. In either case
$$
 C_0=(\sigma z)^t C_M,\qquad D_M=z^tD_0
 \quad\bmod p.
$$
Use (11) and cancel the nonzero factors over the field of Laurent series. It gives $\sigma^t=\sigma^M$, as needed. This finishes Theorem 2, including (5) for both signs.

For Theorem 3 assume $A>d$ and choose $t$ in (5) with $\nu(M-t)=A$. For any integral-valued polynomial $f$ of degree at most $2h+1$ we compare $S(f)$ with the sum to endpoint $t$. For $t<0$ the latter means the negative sum on $[t,0)$ with the same weights $\sigma^i$. Their difference is the sum on $[t,M)$.

With constant weights this last sum is divisible by $p^{A-d}$ by the binomial basis after translation and
$$
 \sum_{i=0}^{M-t-1}\binom i j=\binom {M-t}{j+1},\qquad
 \nu\binom {M-t}{j+1}\ge A-\nu(j+1).
$$
For alternating weights and $p=2$, split into two progressions of length $(M-t)/2$ and apply the same bound after substitution.

For alternating weights and odd $p$ use the products in (4). The length $M-t$ is an even multiple of $p^A$. Pair successive blocks of length $p^A$. At corresponding sites each of the two binomial factors agrees modulo $p^{A-d}$ by the binomial addition formula and $\nu\binom{p^A}j\ge A-\nu(j)$ for $1\le j\le h+1$. The alternating weights are opposite, giving the required agreement.

Thus $G$ agrees modulo $p^{A-d}$ with the matrix for endpoint $t$. The latter factors through the $|t|$ sites of the short interval. On its first $|t|$ rows and columns the determinant is a unit, since the evaluation of the first $|t|$ binomial polynomials on consecutive integers has determinant one, and all the weights are units. By elimination on this minor precisely $|t|$ invariant factors are units, and every remaining entry is zero modulo $p^{A-d}$ after elimination. This includes $t=0$ with empty minor. Together with (7) this proves Theorem 3.

### 5. Restricting to one progression

Let $q=p^j$, $j\ge0$, and $0\le r<q$. Use local coordinates on the class $r$ in (1). Its length is $M$ and its coefficients are $f_{r+qi}$, $0\le i<M$. Fix any $h\ge0$ with $h<M$. For $q>1$ put
$$
 b(q,h)=\left\lfloor\frac{k-q(2h+1)-q/p}{q-q/p}\right\rfloor.
\tag{13}
$$
For $q=1$ require $2h+1<k$ and put $b(1,h)=+\infty$. We use only positive $b(q,h)$.

**Lemma 4.** For every integral-valued polynomial $f$ of degree at most $2h+1$,
$$
 \nu\left(\sum_{i=0}^{M-1} f_{r+qi} f(i)\right)\ge b(q,h).
\tag{14}
$$

For $q=1$ this is (1). Otherwise put $x=1-X$ and $U=1-X^q$. Give a factor $x$ weight one, $U$ weight $q$, and a factor $p$ weight $\phi=q-q/p$. The relation between $U$ and $x$ permits elimination of $x^q$ without decreasing weight. Indeed its coefficient is a unit up to sign and
$$
 \nu\binom q l\ge j-\nu(l)\ge (q-l)/\phi\qquad (0<l<q).
$$
For $l\ge q/p$ use the first factor of $p$ and for $l<q/p$ use two. The quotient in (1) is integral by monic division up to a sign. Eliminate powers in $F$ to leave only $x^l U^i$ with $0\le l<q$, every term of weight at least $k$. On expanding $x^l$ in $X$, the coefficient of $X^r U^i$ thus has valuation at least
$$
 \left\lceil\frac{k-qi-q+1}{\phi}\right\rceil
   =\left\lfloor\frac{k-qi-q/p}{\phi}\right\rfloor .
$$
The representation in the basis $X^r U^i$ is unique by the distinct leading degrees. These coefficients up to signs are the local moments for $\binom{\cdot}{i}$. This proves (14).

### 6. Forced support and interpolation

Compare the local signs with either pattern $\varepsilon\sigma^i$ for $\varepsilon,\sigma\in\{1,-1\}$. Define
$$
 Z=\{i:0\le i<M,\ f_{r+qi}\ne\varepsilon\sigma^i\}.
$$
With $A$ computed at $(M,h,\sigma,p)$ define $e_h$ using (4).

**Theorem 5.** The following bounds hold at the indicated prime.
$$
 |Z|\ \ge\ \#\{j:0\le j\le h,\ e_j<b(q,h)\}.
\tag{15}
$$
If $b(q,h)>e_h$, then for every integral-valued primitive $P$ of degree at most $h$,
$$
 \min_{i\in Z}\nu(P(i))\ \le\ e_h-\nu(2)\ \le\ A-\nu(2).
\tag{16}
$$
In this case there are $h+1$ distinct indices $i_0,\ldots,i_h$ in $Z$ such that
$$
 \sum_{j\ne l}\nu(i_l-i_j)\le \nu(h!)+e_h-\nu(2)
       \qquad(0\le l\le h).
\tag{17}
$$

Indeed by (14) the matrix in (4) is congruent modulo $p^{b(q,h)}$ to the sum of the $|Z|$ outer products of evaluations on $Z$, with weights $2\sigma^i$. For infinite precision read this as equality. At finite precision the number on the right of (15) is the smallest number of generators of the image over the residue ring, by Smith reduction. A sum of $|Z|$ outer products has image contained in the span of $|Z|$ columns, so needs at most that many generators. For the last inference one may take the subgroup killed by $p$ in each finite module. Its dimension equals the number of cyclic summands of positive length. At infinite precision use ordinary rank.

For (16) suppose all $P(i)$ on $Z$ have valuation at least $e_h+1-\nu(2)$. The product test with (14) would give (6) at $a=e_h+1$, impossible. To prove (17) choose $h+1$ sites of $Z$ minimizing the valuation of their Vandermonde determinant. Fix one site $i_l$, and put
$$
 P_l(Y)=\prod_{j\ne l}(Y-i_j).
$$
By a single replacement the valuation of $P_l$ on $Z$ is minimized at $i_l$. Its minimum $m_l$ on the integers is at most $\nu(h!)$ by the $h$-th difference, which equals $h!$. Apply (16) to $p^{-m_l}P_l$. This gives (17).

The selected sites allow interpolation on all integers with loss at most $e_h-\nu(2)$ on values. More precisely, if a polynomial of degree at most $h$ takes integral values at $p$ there, the $l$-th Lagrange basis polynomial has values of valuation at least $m_l-\nu(P_l(i_l))$ on every integer. Thus multiplication by $p^{e_h-\nu(2)}$ makes the interpolant integral-valued. Its ordinary coefficients have cost at most $\nu(h!)+e_h-\nu(2)$, where cost bounds the exponent of $p$ in the denominator. This last assertion also follows immediately from (17).

At fixed $h$ and growing length this is a finite test. More generally the bit cost of evaluating (15) is polynomial in $k+\log n+\log p$ for $h\le k$ and $q\le k$. Indeed a binomial product expands in the binomial basis by counting pairs of subsets by their union. The sums of single binomial polynomials in (4) are coefficients at $z=0$ of
$$
 \frac{1-(\sigma(1+z))^M}{1-\sigma(1+z)}.
$$
They need only degrees through $2h+1$. The entries have $O((h+1)\log(2M))$ bits. Pivot on an entry of least valuation modulo $p^{A+1}$. In its row and column every other entry is a multiple of the pivot, so elimination is possible by inverting the unit part at the needed precision. Continue until all invariant factors are read. The upper bound in Theorem 2 ensures this suffices. For (17) with specified indices a verifier can simply multiply or sum valuations of differences. These statements concern the restriction only.

### 7. A residue whose sum can vanish

At (2) put $p=q=3$, $r=2$, so
$$
 M=(2^k-2)/3,\qquad \nu_3(M)=b.
$$
For the valuation expand $4^{3^b}-1$ by repeated cubing starting at $4-1$. Each step increases the valuation by one. With $h$ as in (3) we have $0\le h<3^b$. Since $M$ is even the offset zero attains $A=b$ in (5), and every nonzero offset gives less. The precision
$$
 b(3,h)=\left\lfloor\frac{k-3(2h+1)-1}{2}\right\rfloor
 \ \ge\ b+1
$$
suffices. Thus (15) gives $h+1$ changes. Both choices of the alternating pattern have zero sum on this class. Its signed sum in the word is divisible by $3^{(k-1)/2}$ by the proof of (14) at local degree zero. If the number of changes were odd, the sum could not vanish since each change contributes two with one sign or the other. It would then take at least $3^{(k-1)/2}/2>h+2$ changes. This proves Theorem 1.

When $k=163$, $M=3897337699549074448543159553910088052415820114602$. At $h=24$ the 25 valuations in (4) for alternating signs are eighteen copies of two, six of three and one of four. The precision in (13) is seven. The count 26 requires only the upper bound four, without this full calculation. It is a lower bound, with no assertion of sharpness for sign words.

A single matrix can therefore detect a requirement absent from the corresponding signed class total. The same reasoning gives a length inequality. Orient (1) so that $F(-1)\ge0$. At an odd prime power $q$ let $S_r$ and $A_r$ be the class sums of $F$ and of alternation starting with plus one. Let $B_r$ be any bound on the number of changes given by (15) for that alternating pattern, with zero allowed when no bound is used. Then
$$
 n\ \ge\ F(-1)+\sum_{r\bmod q}\max\{|S_r-A_r|,2B_r\}.
\tag{18}
$$
Indeed the left side less $F(-1)$ is twice the total number of changes. In a particular class we can also require the number of changes to agree with $(S_r-A_r)/2$ modulo two. The same method with either constant pattern limits the two possible sign counts separately.

### 8. Lengths near the binary order bound

Now put
$$
 T=2^v,\qquad K=T-1,\qquad N=2^K,\qquad n/T\text{ odd}.
\tag{19}
$$
Modulo two the order of every word of length $n$ is exactly $K$. This follows by reducing $F$ to $1+X+\cdots+X^{n-1}$. Thus order at least $K$ implies exact order $K$, and after negation if needed $F(-1)$ is a positive odd multiple of $N$. The only possible reflection of such a word is $f_{n-1-i}=-f_i$ since the leading term at one changes sign under reversal. We use either no imposed reflection or this prescribed reflection throughout the following comparison.

For $p=3,5$ and $l$ a positive power of $p$ let $M_l=M_l(n,K)$ be the minimum sum of absolute values over integral cycles $S$ of length $l$ satisfying
$$
 S=(1-X)^K G\bmod(X^l-1),\qquad S_i\equiv\#\{0\le j<n:j\equiv i\bmod l\}\pmod2
\tag{20}
$$
for integral $G$. Impose negative reversal $i\leftrightarrow n-1-i$ in the reflected test. Use $p=3$ if $3\nmid n$ and $p=5$ if $3\mid n$ and $5\nmid n$. Put $Q$ equal to the largest power of $p$ at most $4K$.

For $N\le n<2N$ Part A Lemma 1 gives failure below $N+M_Q-4K$ and success above $N+M_Q+K^{10000008}$ at the order $K$ for sufficiently large $v$. The lower condition $n\ge N$ is necessary in any case. The issue here is what a solution must look like inside the uncertainty interval. We allow any fixed $C>0$ in
$$
 |n-N-M_Q|\le K^C.
\tag{21}
$$

For clarity, we include the facts about the minima used below. At length one start with the zero cycle. At a transition from $l$ to $pl$ with $l$ a power of $p$ including one, lift the multiplier in (20) arbitrarily. Transfers between two children of one label are allowed in multiples of
$$
 E=p^{\lceil(K-1)/((p-1)l)\rceil}.
$$
Indeed at a primitive $pl$-th root $\zeta$, $(1-\zeta)^{(p-1)l}$ is associated to $p$, by multiplying the geometric sums indexed by the units modulo $pl$. Thus the quotient $E/(1-\zeta)^{K-1}$ is in $\mathbb Z[\zeta]$. Represent it by an integral polynomial and multiply by $1+\cdots+X^{l-1}$ and $(1-X)^K$. The result agrees with $E(1-X^l)$ at every $pl$-th root. Rotation gives the transfers.

In each fiber round $p-1$ values to within $E$ of the parent average with the required parity and the given residue modulo $E$, and set the last by summation. The parent ensures both congruences at that last place. For reflection, average the lift with its negative reverse modulo $E$, where two is invertible. Match the rounded values on paired fibers and on the fixed fiber pair all children except the fixed child, setting that one to zero. The prescribed parity there is even since reversal pairs actual sites. Twice the result is in the image in (20) by the transfers. The image has odd index on sum-zero cycles, since $1-X$ has that whole image at the first power and its action on sum-zero cycles has absolute determinant $pl$ by the product over nonidentity roots. This proves membership also after division by two.

Projection cannot increase cost. The rounding increases the cost by at most $p^2lE$, by the triangle inequality. These bounds prove finiteness of the minima, and for each fixed $l=p^a>1$ and all large $K$ give
$$
 \begin{aligned}
 M_Q&=O_p(Kp^{K/(p-1)}),\\
 0\le M_Q-M_l&=O_p(Kp^{K/((p-1)l)}),\\
 p^{\lfloor(K-l/p)/(l-l/p)\rfloor}&\mid M_l.
 \end{aligned}
\tag{22}
$$
The last assertion follows by the same weight reduction as in §5 at degree zero on an integral representative $(1-X)^K G$. An integral cycle multiplier has an ordinary polynomial representative. All comparisons use the same reflection flag.

### 9. Distribution on every fixed level

**Theorem 6.** On (19)–(21), for the chosen prime and either test, fix any power $q$ of $p$, including one. For every word satisfying (1) with $k=K$, in every class modulo $q$ there are at least
$$
 \left(\frac12-o(1)\right)\frac Kq
\tag{23}
$$
differences from each of the two constant and two alternating patterns in local coordinates. One can choose this many different sites with
$$
 \max_i\sum_{j\ne i}\nu_p(i-j)
              \le \frac{K}{2q(p-1)}+o(K)
\tag{24}
$$
where $i,j$ are the selected local indices. The conclusion even holds for a word without a reflection condition when the minimum in (21) was calculated with reflection.

We first claim that at these lengths, for every fixed $c>0$,
$$
 \max_{|t|\le K^c}\nu_p(n-t)=o(K).
\tag{25}
$$
The offsets are integers. Suppose there are infinitely many instances with $\nu_p(n-t)\ge\delta K$ for some $\delta>0$. Fix the prime by taking a subsequence and choose a fixed $l=p^a>1$ so large that
$$
 \lambda=\frac1{(p-1)l}<\delta .
$$
Set $x=N$ and $y=n-t-M_l$. By (21) and (22),
$$
 |x-y|\le p^{(\lambda+o(1))K},\qquad
 \nu_p(y)\ge\min(\delta,p\lambda)K-O(1).
\tag{26}
$$
In particular $y/x$ tends to one and $y\ne x$ eventually.

Apply the $p$-adic Subspace Theorem (Evertse, Theorem 1.1) at infinity, two and $p$. Use the forms $x,x-y$ at infinity and $x,y$ at both finite places, with $|p|_p=p^{-1}$ and likewise for two. The product at these three places is at most
$$
 |x-y|\,p^{-\nu_p(y)},
$$
since $x=2^K$. This is exponentially small in $K$, hence smaller than a fixed negative power of $\max(|x|,|y|)$. Division by the positive greatest common divisor to make a primitive pair does not increase the product by the product formula. It also decreases the height. The theorem puts the pairs on finitely many rational lines. The ratio tending to one would have to equal one eventually, a contradiction. This proves (25).

For each label its size $M$ satisfies $|qM-n|<q$. The maximum in (5) at all $h\le K$ is $o(K)$ by (25), using $t$ there of size at most $q(K+1)$. For any fixed $0<\eta<1$ take $h=\lfloor(1-\eta)K/(2q)\rfloor$. For $q>1$ the precision in (13) is at least a positive multiple of $K$ for all large $K$. At $q=1$ the global degree condition holds. Therefore (16) and (17) apply. The factorial valuation is at most $h/(p-1)$ by summing the counts of multiples of the successive powers. Let $\eta$ decrease to zero, or choose $h$ largest up to $\lfloor K/(2q)\rfloor$ with the required degree and precision. This proves (23) and (24).

Thus even if the primary class has a zero sum and a size divisible by a very high power of $p$, the interval endpoints restrict how many of its sites may be left unchanged. This use of the Subspace Theorem gives no effective starting value.

## Part E. Certificates in the branch at five

### 1. Statement

For signs $f_i$ write
$$
 F(X)=\sum_{0\le i<n}f_i X^i,\qquad x=1-X.
$$
Order at least $k$ means $x^k\mid F$, or
$$
 \sum_{0\le i<n}f_i i^j=0\qquad (0\le j<k),
\tag{1}
$$
by the falling factorial basis, with $0^0=1$. Exact order requires a nonzero next sum. See Buhler, Golan, Pratt and Wagon for the connection to equipowerful partitions. Allow an unrestricted word, require $f_{n-1-i}=(-1)^k f_i$, or forbid either common reflection sign. The prescribed sign stays fixed in the at-least question. At exact order it is the only possible reflection sign, by the first nonzero term at one.

**Theorem 1.** On binary inputs
$$
 3\mid n,\qquad 1\le k\le\lfloor\log_2 n\rfloor,
\tag{2}
$$
each of these six decision problems belongs to NP. For every sufficiently large $n$ in this domain the two order conventions give identical answers for each choice of symmetry condition. The unrestricted answer also coincides with the answer forbidding reflection.

The key step in the proof is an integral adjustment at five. We state precisely the earlier results used for the reduction and for analytic realization. Even with those inputs, a direct application of the certificate theorem of Part C would leave an extra condition on the size of one class. Here the isolated changes in that class can themselves be useful, even if they do not supply a single additional progression containing many changes.

The verifier uses the binary length. Neither a polynomial time procedure for finding the certificate nor an efficient generator for the signs follows. The language can be taken to reject inputs outside (2). The proof gives an eventual test and permits a finite table for smaller lengths, with no numerical bound for the table.

### 2. Inputs and reduction

Put $T(n)=2^{\nu_2(n)}$. Reduction modulo two gives $U_n=1+\cdots+X^{n-1}$ of order exactly $T(n)-1$ at one, so $T(n)>k$ is necessary. Write $K=\lfloor\log_2 n\rfloor$. Use the noncritical reduction in the introduction with this cap. For sufficiently large $K$, binary eligibility suffices at every request through $K$, with exact order and the desired symmetry condition, except possibly at
$$
 k=K=T(n)-1,\qquad T=K+1,\qquad N=2^K .
\tag{3}
$$
At (3) any solution already has exact order $K$, and we may orient it by $F(-1)=N$. Indeed $F(-1)/N$ is odd by the same reduction, and $n<2N$.

If $15\mid n$ at (3), Part B Theorem 1 gives the exact test
$$
 n\ge\sum_{u\mid T/2}u\,2^{T/u-1}
$$
for every flag. It costs polynomial time. It remains to consider $5\nmid n$ at (3). Set
$$
 D=5^{T/4-1},\quad
 w=\begin{cases}6& n\equiv\pm2\bmod 10,\\8&n\equiv\pm4\bmod 10.\end{cases}
$$
Use $Q$ equal to the largest power of five at most $4K$. For any power $q$ of five let $M_q$ be the minimum $\ell^1$ norm of an integral vector of class sums $S$ satisfying
$$
 S=x^K G\bmod(X^q-1),\qquad
 S_i\equiv\#\{0\le j<n:j\equiv i\bmod q\}\pmod 2
\tag{4}
$$
for an integer polynomial $G$. Impose negative reversal on the cycle, $S_{n-1-i}=-S_i$, only for the prescribed-reflection question. Thus for neither reflection we use the ordinary minimum. Part A Lemma 1 gives
$$
 n<N+M_Q-4K\quad\text{excludes existence},\qquad
 n>N+M_Q+K^{10000008}\quad\text{suffices}.
\tag{5}
$$
In the second comparison the ordinary minimum permits forbidding both reflections. The rounding bound Part D (22) and the first profiles Part C (8) give
$$
 M_5=wD,\qquad 0\le M_Q-M_5=O(K5^{K/20})
\tag{6}
$$
for both minima.

There are two certificate options. First accept a cycle satisfying (4) at $Q$ with norm strictly below $n-N-K^{10000008}$. Such a cycle certifies success by (5), and one exists whenever the sufficient inequality holds. The cycle fits in polynomially many bits. To check cyclic divisibility take $K$ successive cyclic antiderivatives for $1-X$. At each step the input must have sum zero. Choose the output with sum zero up to the penultimate step, since it must itself be a difference if another step remains. Reject if this normalization is nonintegral. At the final step use any integer constant of integration. This is equivalent to (4) since the kernel on a cycle consists of constants. The entries grow by at most a factor $2Q$ per step with the final constant chosen by fixing one entry to zero.

For every true instance without this certificate we have
$$
 |n-N-M_Q|\le K^{10000008}.
\tag{7}
$$
In particular by (6) we are in the window
$$
 N\le n\le N+(w+1)D.
\tag{8}
$$
The second option checks (8), without requiring verification of (7). For negative reflection use Part C Theorem 1, which has no further hypothesis at five for this flag. For $w=8$ the same theorem covers the other flags. We give the remaining verifier below, including a proof that a positive answer using an unrestricted word gives an asymmetric one. Thus in this last case (7) may use the ordinary minimum throughout.

### 3. The certificate at cost six

Throughout the rest of the proof assume (2), (3), $5\nmid n$, $w=6$ and (8), with $K$ sufficiently large. Write $\sigma_i=(-1)^i$, and $A(X)=\sum_{0\le i<n}\sigma_i X^i$. For a solution oriented as above let
$$
 Z=\{0\le i<n:f_i\ne\sigma_i\},\qquad
 F=A-2H,\qquad H=\sum_{i\in Z}\sigma_i X^i,\qquad
 L=|Z|=(n-N)/2 .
\tag{9}
$$
Let $0\le c<5$ satisfy $2c\equiv n-1\bmod5$. With labels starting at $c$, the sums of $F$ at five are necessarily
$$
 S=\pm D(0,-2,1,-1,2).
\tag{10}
$$
Indeed their norm is at most $2L+5\le 7D+5$. The entries are divisible by $D$ and after division have zero sum, first and second moments vanishing modulo five, and odd entries at offsets two and three by Part C §2. The norm after division is even, hence at most six. Enumeration gives (10).

We use the ordinary test of Part C §3 with just its main cells. Here is the full data format. Put
$$
 a_0=\left\lceil K/\lceil\log_2 K\rceil\right\rceil,\qquad
 B=\lceil K/500\rceil .
$$
For each prime $\ell\le B$ let $Q_\ell$ be its largest power at most $B$. In particular $Q_5$ is smaller than the $Q$ of §2. Partition the integers initially by residues modulo ten, splitting selected progressions into five children at a time. Use at most $K^7$ final cells
$$
 i=r+d_r j,\qquad d_r=2\cdot5^{b_r},\qquad
 0\le r<d_r,\qquad 1\le b_r\le a_0 .
\tag{11}
$$
A cell means the entire progression. Its segment lies in $[0,n)$. Its local index is $j$.

* On a frozen cell list at most $K^{30100}$ distinct changes in the segment. On an active cell specify a count $h_r\ge K^{30000}$, at most the segment size. Check the total count $L$ and the induced sums (10) using (9) and the parities.
* At each residue modulo five except $c$, require one whole depth-one active cell of count at least $D/4$. Require both parities among these four main cells.
* Supply an integer Laurent polynomial $H$ supported on the frozen changes and on active cells. Keep the coefficients $\sigma_i$ at the listed changes. On active cells permit at most $K^{12}$ terms altogether, indices of absolute value at most $2n$, and absolute indices and coefficients of at most $K^{20}$ bits.

For each active cell put $H_r^*=\sigma_r h_r$. Check
$$
 \begin{aligned}
 x^K&\mid A-2H,\qquad |H'(-1)+(n-1)L/2|\le nD/K^{1000},\\
 \sum_{i\in r} H_i&=H_r^*,\\
 \lvert \sum_{i\in r,\ j\equiv t\bmod Q_\ell}H_i-H_r^*/Q_\ell\rvert
 &\le h_r/K^{1000}\qquad (0\le t<Q_\ell).
 \end{aligned}
\tag{12}
$$
In (12), $i\in r$ denotes membership of the cell and $j$ is as in (11). Use every indicated prime. Taylor expansion at one to the stated precision uses binomial coefficients at signed indices and $A=(1-X^n)/(1+X)$. A reader imposes the size limits on the way in. Thus verification uses polynomial bit cost.

### 4. Where a new adjustment is needed

Here are the parts of Part C used with no additional cells. We describe their hypotheses to separate the analytic input from the new argument.

* Starting with a word, the refinement in Part C §§5–6 produces (11) and the counts. Its main-cell estimate at five uses the four noncentral progressions. Interpolation with $K/4+O(1)$ nodes in each gives ordinary coefficient cost $(5/16)K+O(\log K)$ at five. The improvement on a main cell is at least $K/4-O(1)$, so all four required counts pass the refinement rule. The rule and its termination do not require a paired partition. By Part C §7 one can obtain (12) through the local labels at $Q_5$, except for the derivative. This changes only active coefficients, allowing arbitrary finite Laurent support there.
* After the derivative is adjusted, Part C §§9–11 give the remaining local labels and the size bounds. In particular at the first size three the alternating sums vanish because $6\mid n$. The construction uses the derivative congruence and that no prime other than two and five divides the generator of the active alternating values at order $K-1$. We verify the latter fact below. Both parities on main cells are available. The argument permits any frozen locations consistent with their counts and the Taylor condition. Compression preserves the derivative.
* From the resulting certificate, the real means and Fourier test Part C §§12–17 give a word with the prescribed data, even forbidding both reflections. In the comparison of small residues, Part C (34)–(38), the cost coefficient $5/16$ is available regardless of pairing and $(5/16)\log_2 5<0.93$. The construction of means uses the centered derivative in (12). The frozen sites need no distribution beyond the stated counts and moments.

These inputs use only the window (8). For clarity about the scope of Part C, its ordinary application with a zero in a specified row includes extra progressions above $c$. The estimates just quoted use either the version of its Lemma 3 without extra progressions or the two main parities alone. It is the ordinary derivative step in Part C §8 that used additional progressions to pick opposite parities over $c$ with enough available shifts. This is the step we replace.

We need to prove the existence of the certificate only for true instances in (7). Fix such an instance and its original word. The set $Z$ below always refers to (9), before the transfers in Part C §7. Write $\nu=\nu_5$ with $\nu(0)=+\infty$. We use two consequences of Part D.

* If $h=\lfloor(K-2)/2\rfloor$ and $P$ is a rational polynomial of degree at most $h$, then
$$
 \min_{i\in\mathbb Z}\nu(P(i))\ \ge\
 \min_{i\in Z}\nu(P(i))-o(K).
\tag{13}
$$
* There are changes in $Z$ of both parities congruent to $c$ modulo five.

For (13), normalize the minimum on the integers to zero by a power of five for nonzero $P$. The alternating test Part D (16) at the whole length applies since $2h+1<K$. Its loss is bounded by the maximum of $\nu(n-t)$ for $|t|\le h$, which is $o(K)$ by Part D (25) under (7), independently of the polynomial or solution. This is where the Subspace Theorem enters. For the second assertion, Part D Theorem 6 at size five supplies at least one change over $c$. The number of sites in that class is even by reflection of the indices. Its alternating sum is zero, and so is the sign sum (10). The signed changes there thus add to zero.

### 5. Moving sites in the integer problem

Let
$$
 d=2\cdot5^{a_0}Q_5,\qquad
 V(i)=(1,i,\ldots,i^{K-2})^\top,\qquad
 W(i)=(V(i),\sigma_i)^\top .
$$
Here $W$ denotes a column formed by appending one coordinate. Write $e$ for the last unit vector and $W(R)=\sum_i R_i W(i)$ for Laurent polynomials $R$. In particular the last entry is $R(-1)$. Write $\mathcal L$ for the lattice generated by $W(i)$ at the active sites, allowing every integer of every active progression. These columns have full rank. A polynomial constant on even one progression is constant identically, whereas the two main parities give opposite signs.

For a prime $l$ use the local span over $\mathbb Z_{(l)}$, the rationals integral at $l$. A rational vector belongs to this span exactly when each rational functional integral there takes an integral value at $l$ on it. This follows by using a lattice basis and its dual. Membership at every prime gives membership in $\mathcal L$ itself by testing each basis coefficient.

At each $l\ne5$ the local span contains every $W(i)$. For $l=2$ approximate $i$ to arbitrary precision from a main progression of the same parity. At other primes different from five this also works since ten is a unit. Apply this approximation to each dual functional. By taking the $(K-1)$st difference over consecutive integers, the span therefore contains $2^{K-1}e$. This proves in particular the assertion about the generator used in §4.

We will add $(1-X^d)R$ to the lift $H$ of §4. If $W(R)=m e$, all moments of $R$ through degree $K-2$ vanish. The addition preserves the Taylor condition and changes $H'(-1)$ by $d m$, since $d$ is even. For the active part of $R$ it preserves all cell totals and $Q_5$ labels. On the frozen part we allow the following special summands, one for each frozen change $i\in Z$,
$$
 R_i^{\rm move}=-\sigma_i X^i U_{s_i}(X^d),\qquad
 U_s(Y)=\frac{1-Y^s}{1-Y}\qquad(s\in\mathbb Z).
\tag{14}
$$
Thus the change moves from $i$ to $i+d s_i$. This remains in its cell with the same parity and local label at $Q_5$. Here $U_s$ is a Laurent polynomial also for negative $s$, and $U_0=0$.

**Lemma 2.** Under the two properties of $Z$ in §4, every multiple $m$ of
$$
 2^{K-1}5^J,\qquad J=\lceil 0.248K\rceil
\tag{15}
$$
has $W(R)=m e$ for an integral $R$ supported on active progressions together with summands (14). The new frozen locations can all be taken distinct in $[0,n)$.

We prove the lemma in §§6–10. Since $\log d=o(K)$ and $D=5^{K/4-3/4}$, we have
$$
 d\,2^{K-1}5^J=o(nD/K^{1000}).
\tag{16}
$$
Rounding the desired derivative correction to the nearest such multiple gives the derivative bound in (12). This step is an existence argument. We do not have to supply $R$ or the original word to the verifier.

### 6. Averaging before taking the linear term

Use the invertible rational linear operator $\mathcal B$ on columns defined by
$$
 \mathcal B W(i)=\left(\int_0^1 V(i+dt)\,dt,\ \sigma_i\right)^\top .
\tag{17}
$$
It is triangular on powers with unit diagonal and fixes $e$. Integrals in this proof are just rational polynomial operations. On a dual vector $(P,b)$, evaluating on the transformed columns gives
$$
 \tilde P(i)+b\sigma_i,\qquad
 \tilde P(Y)=\int_0^1 P(Y+dt)\,dt,\qquad \deg P\le K-2 .
$$
Write $\Delta_d P(Y)=P(Y+d)-P(Y)$. We have
$$
 P=\sum_{l=0}^{K-2}\frac{(-1)^l}{l+1}\Delta_d^l\tilde P,
 \qquad
 dP'=\sum_{l=1}^{K-2}\frac{(-1)^{l-1}}{l}\Delta_d^l P .
\tag{18}
$$
Indeed translation is the exponential of $d$ times differentiation. Averaging has series $(\exp(z)-1)/z$ in this operator. Its inverse is $\log(1+u)/u$ in the difference operator, by the formal substitution $u=\exp(z)-1$. All series act by finite truncation.

The reason for the transform is the exact identity
$$
 \mathcal B W(X^i U_s(X^d))
   =\left(\int_0^s V(i+dt)\,dt,\ s\sigma_i\right)^\top .
\tag{19}
$$
The successive intervals join, with opposite orientation for negative $s$. Thus the linear term is $sW(i)$ with an **untransformed** column. For $5^\lambda\mid s$ the difference from this linear term has each entry of valuation at least
$$
 2\lambda-\lceil\log_5 K\rceil.
\tag{20}
$$
Indeed each remaining term in the integrated power contains $s^{j+1}/(j+1)$ for some $j\ge1$ and an integer factor. Without averaging, the term $s(s-1)/2$ in a sum of first powers already has a linear contribution.

### 7. Two local spans at five

Put
$$
 \lambda=\lceil 0.17K\rceil,\qquad \tau=\lceil0.32K\rceil .
$$
Let $\mathcal L_0$ be the local span at five of the transformed active columns $\mathcal B W(i)$. Let $\mathcal L_1$ be obtained by adjoining $5^\lambda W(i)$ for each original frozen change. We claim
$$
 5^\tau\mathbb Z_{(5)}^K\ \subseteq\ \mathcal L_0,
 \qquad 5^J e\in\mathcal L_1 .
\tag{21}
$$

For the first assertion take a dual functional $(P,b)$ integral on $\mathcal L_0$. Thus $\tilde P(i)+b\sigma_i$ is integral at five on every active progression. By (18), since translating by $d$ preserves every progression and parity,
$$
 \nu(P(i)+b\sigma_i)\ge -O(\log K),\qquad
 \nu(P'(i))\ge -\nu(d)-O(\log K)=-o(K)
\tag{22}
$$
on the same sites. Inverting the average leaves the constant on the progression unchanged. Differencing then removes it.

Interpolate $P'$ at $K-2$ sites distributed equally up to unit errors among the four main progressions. Within each take consecutive positions in local coordinate. Only nodes on the same progression contribute a factor of five in the Lagrange denominator. Among $a$ sites the valuation is at most
$$
 a-1+\nu((a-1)!)\le 5(a-1)/4
\tag{23}
$$
by the two factorials on the sides of the given site. All numerator coefficients are integers. Consequently the coefficients of $P'$ have valuation at least $-5K/16-o(K)$. Integration loses $O(\log K)$. Evaluate (22) at two main sites of opposite parities to bound $b$ and the constant coefficient as well, since two is a unit. This proves the first inclusion by duality.

Suppose now that the second assertion fails. Some rational dual functional integral on $\mathcal L_1$ has $\nu(b)<-J$. Write $Q_*(Y)=-P(Y)/b$. The coefficient cost, meaning the largest denominator exponent at five, is bounded by
$$
 (5/16-0.248)K+o(K)<0.066K.
\tag{24}
$$
On every active site (22) gives $\nu(Q_*'(i))\ge 0.248K-o(K)$ and $\nu(Q_*(i)-\sigma_i)\ge 0.248K-o(K)$. On a frozen change $i$, integrality on the added column gives
$$
 \nu(Q_*(i)-\sigma_i)\ge J-\lambda\ge 0.077K
\tag{25}
$$
for large $K$. Thus (25) holds on all of $Z$. We show this is impossible.

### 8. Using the changes twice

Here is the effect of (13) on polynomials of degree greater than $h$. If a rational polynomial $G$ of degree at most $2K$ has coefficient cost at most $\gamma K$ and its values on $Z$ have valuation at least $uK$, then
$$
 \nu(G(i))\ge \min\{u,1/8-\gamma\}K-o(K)
 \qquad(i\in\mathbb Z).
\tag{26}
$$
In the binomial basis the coefficient at index $j$ has valuation at least $\nu(j!)-\gamma K$. Indeed the expansion of a monomial in falling factorials is integral, by multiplying by the variable one step at a time. For $j>h$ the factorial valuation is at least $K/8-O(\log K)$, summing the floors in Legendre's formula. Delete all these terms. The error on every integer has the stated bound with $1/8-\gamma$ in place of the minimum. Apply (13) to the remainder and restore the terms. Also the valuation bound on all integers holds for the derivative with at most a further $O(\log K)$ loss, by (18) at step one through the degree of $G$.

Apply (26) with $G=Q_*$, $\gamma=0.066$ and $u=0$. This gives $\nu(Q_*'(i))\ge-o(K)$ on all integers. We can now interpolate $Q_*'$ again using the previously missing class. Allocate $K/24+O(1)$ sites to the progression $c+5j$ and $23K/96+O(1)$ to each main progression, with $K-2$ sites in all. Use consecutive local indices in each. The cost on the main progressions is reduced by the strong derivative estimate after (24). By (23) the coefficient cost is at most
$$
 K\max\{5/96,\ (5/4)(23/96)-0.248\}+o(K)<0.053K .
\tag{27}
$$
Integrate and determine the constant by a single value at a main site. Thus the cost of $Q_*$ is below $0.054K$.

Apply (26) again with
$$
 G=Q_*^2-1,\qquad \gamma=0.108,\qquad u=0.077.
$$
The value bound follows from (25). Since $1/8-0.108=0.017$, both $G$ and $G'$ have values of valuation at least $0.015K$ on all integers. Hence $Q_*$ is a unit at every integer and
$$
 \nu(Q_*'(i))\ge 0.015K \qquad(i\in\mathbb Z)
\tag{28}
$$
by $G'=2Q_*Q_*'$.

### 9. Opposite parities on one class

For $R_*(Y)=Q_*'(c+5Y)$, the ordinary coefficient at degree $j$ has valuation at least $j-0.054K$ by substitution. The binomial coefficient at index $j$ therefore has valuation at least
$$
 \max\{0.015K,\ \nu(j!)+j-0.054K\}.
$$
The first bound follows by differences from (28). The second follows by expansion in falling factorials, since only ordinary degrees at least $j$ contribute. On returning to ordinary coefficients each binomial term costs at most $\nu(j!)\le j/4$. The resulting valuation bound is consequently at least
$$
 \min_{j\ge0}\max\{0.015K-j/4,\ j-0.054K\}
 \ \ge\ (4\cdot0.015-0.054)K/5=0.0012K .
\tag{29}
$$
Integrate $5R_*$, losing at most $O(\log K)$, to see that $Q_*(c+5Y)$ is constant modulo five on the integers. This contradicts (25) on the opposite parities over $c$ in §4 and proves (21).

The intermediate improvement (27) matters. Merely squaring at the cost in (24) could miss the $1/8$ bound in (26).

### 10. Integral placement and completion

Let $m$ satisfy (15). By (21) there exist coefficients $a_i$ integral at five, indexed by frozen changes, with
$$
 m e-\sum_i a_i5^\lambda W(i)\ \in\ \mathcal L_0 .
\tag{30}
$$
Choose integers $s_i$ in the residue classes
$$
 s_i\equiv-\sigma_i a_i5^\lambda\bmod 5^\tau .
\tag{31}
$$
This is possible since denominators prime to five are units. Each allowed new location $i+ds_i$ ranges over a progression of step $d5^\tau$. There are at least $\lfloor n/(d5^\tau)\rfloor$ options in the interval, which exceeds $K^{30107}$ for sufficiently large $K$, since $5^{0.32}<2$ and $\log d=o(K)$. There are at most $K^{30107}$ frozen changes. Choose new sites greedily, avoiding all previously chosen sites. A simultaneous move can reuse an original site that is vacated. Each new site remains in its own frozen cell, disjoint from all active cells.

As $2\lambda-\lceil\log_5 K\rceil\ge\tau$ eventually, (19)–(20) give, entry by entry,
$$
 \mathcal B W(R_i^{\rm move})\equiv
 -\sigma_i s_i W(i)\equiv a_i5^\lambda W(i)\pmod{5^\tau}.
$$
By both parts of (21) and (30), the transformed residual lies in $\mathcal L_0$. Undo $\mathcal B$, which fixes $e$. Thus
$$
 m e-\sum_i W(R_i^{\rm move})
$$
belongs to the local span of $\mathcal L$ at five. At every other prime this follows from §5 and $2^{K-1}\mid m$. Therefore an integral Laurent polynomial on the active sites realizes this residual. Add it to the summands (14) to obtain the required $R$. This proves Lemma 2.

For an original solution at (7) take the lifted data of §4, and make the adjustment of §5 using the lemma. The active counts, main cells, local labels at $Q_5$ and Taylor condition are preserved. The new frozen changes are literal, pairwise distinct and have the same counts per cell. They need no further property of the original set $Z$. In particular the endpoint tests were only needed before moving them. Use Part C §§9–11 as specified in §4, with the frozen terms now at their new locations, to get exactly (12) in the required sizes. Conversely the realization input of §4 applies to any certificate passing §3 throughout (8). It makes no use of (7), of estimated endpoint losses, or of any chosen original signs. This proves Theorem 1.

## Part F. From a local lift to signs

### 1. Statement

Let $n$ be sufficiently large. Given $1\le k\le l=\lfloor\log_2 n\rfloor$, ask for $n$ consecutive coefficients $\pm1$, starting at degree zero, giving order at least $k$ at one. Use the ordinary flag, the flag requiring reflection of sign $(-1)^k$ or the flag forbidding both reflection signs. Put
$$
 v=\nu_2(n),\quad T=2^v,\quad K=T-1,\quad N=2^K .
$$
Use the introduction and Part E §§1–2 for the initial reduction. The same test applies to exact order. Reject $k>K$. Accept $k\le K$ except that **$k=l=K$ requires a further test**. Here every solution is exact by reduction modulo two. Reflection can only be negative. If $15\mid n$ use Part B and accept exactly for $n\ge\sum_{u\mid T/2}u\,2^{T/u-1}$.

Otherwise let $p=3$ if $3\nmid n$, and $p=5$ if $3\mid n$. Put $D=p^{T/(p-1)-1}$. In the table $c=(n-1)/2\bmod p$ is label zero, and $a$ increases from $c$ around the cycle. Use both overall signs for every displayed row.
$$
\begin{array}{c|c|c|l}
 p&n&w&\omega\\\hline
 3& &2&(0,1,-1)\\
 5&\pm2\bmod10&6&(0,-2,1,-1,2)\\
 5&\pm4\bmod10&8&(0,-3,-1,1,3),\ (0,-1,3,-3,1)
\end{array}
$$
At $w=8$ under either flag allowing an asymmetric word (ordinary or forbidding both reflections), use the exact test $n\ge N+8D$ from Part C §2. In all remaining tests accept if
$$
 n>N+wD+p^{\rho K},\qquad \rho=.18\ (p=3),\quad .06\ (p=5).
 \tag{1}
$$
Indeed Part A (1b) starting with a row of norm $wD$ at $p$ gives error $O(Kp^{K/(p(p-1))})$ at the largest power at most $4K$. Hence Part A Lemma 1 applies. Work below that cutoff. Negate the word if necessary to give $F(-1)=N$. Then $F=A-2H$ with $A_i=\sigma_i=(-1)^i$ and $H_i$ either zero or $\sigma_i$. There are $L=(n-N)/2$ changes. The sums of $F$ at $p$ must be $D\omega$ for one row above, by Part C §2. Define
$$
 z_a=\frac12\left(\sum_{i\equiv a\bmod p,\ 0\le i<n}\sigma_i-D\omega_{a-c}\right),\qquad
 M=\frac12\left(L-\sum_{a\ne c}|z_a|\right).
 \tag{2}
$$
The $z_a$ sum to zero, $z_c=0$ and $z_{n-1-a}=-z_a$. Thus $M$ is an integer. Discard a row if $M<0$. Otherwise $M=O(p^{\rho K})$.

**Theorem 1.** Compute the cost $m$ in §2 for each remaining row, using paired costs when requiring reflection and ordinary costs otherwise.

The answer is yes exactly when some $m\le M$. At three, if the ordinary test passes only at equality, any solution must use exactly $M$ changes of each parity above $c$, and no changes on the minority parity of any other label.

This part proves necessity and gives sufficiency except for the ordinary and asymmetric conclusions at three at equality. We will finish that case in Part R, after studying the distribution of changes on the center. This second test uses actual sites there, which is useful in passing from counts to a word. It still gives no effective starting length.

### 2. The finite cost

Use original labels $a$. The main progression $I_a$ for $a\ne c$ consists of all integers $i\equiv a\bmod p$ with $\sigma_i=\operatorname{sign}z_a$. It has stride $2p$. The opposite parity at the same label is the minority. Define $V(i)=(\binom ia)_{1\le a<K}$ and extend by linearity to Laurent polynomials, with $V(X^i)=V(i)$. Take
$$
 R=\mathbb Z_{(p)},\qquad
 \mathcal L=\sum_{a\ne c,\ i\in I_a} R\,(V(i+2p)-V(i)),\qquad
 G=R^{K-1}/\mathcal L .
 \tag{3}
$$
The letters $a$ used as Taylor degrees in $V$ are independent of residue labels. Pick one $i_a$ on each main progression, using reflected choices on mate progressions. Put
$$
 J=\frac12\left(A-(1-X)^K\sum_{j=0}^{n/T-1}(-1)^jX^{Tj}\right),\qquad
 Y=V(J)-\sum_{a\ne c} z_a V(i_a).
 \tag{4}
$$
Here $V(J)=V(A)/2$ so one can evaluate it by a truncated geometric series. The representative $J$ is integral, antisymmetric in grade $n-1$, with $J(1)=0$, $J(-1)=L$. Indeed $x^K$ for $x=1-X$ has all $T$ coefficients odd and reverses negatively. Its multiplier is reciprocal in grade $n-T$ since $n/T$ is odd. At minus one all $X^{Tj}$ equal one, so the alternating block coefficients sum to one. Thus the product is odd at every site and has value $N$ at minus one.

Select a subset $C$ of **actual** sites over $c$ in $[0,n)$. Require $b$ sites of each parity for some $b\ge0$, with
$$
                \sum_{i\in C}\sigma_i V(i)=Y\quad\text{in }G .
 \tag{5}
$$
In the paired test require $C$ stable under reversal and $b\equiv M\bmod2$. Take $m$ to be the least such $b$, or infinity if none exists. One may truncate at $M$.

Here is necessity. On any noncentral label with $d_a$ minority changes we must have $|z_a|+d_a$ main changes. The center has equal counts of the two parities. Thus $b+\sum d_a=M$, with the sum even under pairing. A minority site has the same class of $V$ in (3) as every main site in its label, since one can approximate it to arbitrary $p$-adic accuracy by main sites. This argument uses a full rank lattice, established also by the determinant in §3. Summing now gives (5) since the sum coordinate agrees separately. This proves all necessary assertions, including the restriction at equality.

### 3. Size

**Proposition 2.** With $r=K-1$ the ordinary test costs at most $p^{r^2/(2(p-1)^2)+O(K\log K)}$ bit operations. The paired test costs at most $p^{r^2/(4(p-1)^2)+O(K\log K)}$. This is an upper bound for computing the residue costs, without an assertion of practicality.

Write $\nu=\nu_p$. Distribute $r$ nodes as equally as possible among the $p-1$ main progressions. Take consecutive nodes within each. The differences in (3) at them form a basis over $R$. In fact the valuation of their determinant, with counts $t_a$ on the progressions, is
$$
 E=r+\sum_a\sum_{j<t_a}\big(j+\nu(j!)\big)-\sum_{j<r}\nu(j!).
 \tag{6}
$$
This is the Vandermonde determinant with leading coefficients $2p/j!$, $0\le j<r$. The within-progression sum is minimal for consecutive nodes. Count all congruent pairs at each successive depth. An equal split up to one at each modulus minimizes each count and consecutive local indices attain all those minima. The displayed increments increase with $j$, proving optimality of the balanced allocation. Cramer's rule then includes every other generator in the span. Hence $|G|=p^E$.

For pairing keep only the $t=r/2$ coordinates
$$
 V_-(i)=\left(\binom{2i-(n-1)}{2j+1}\right)_{0\le j<t}.
$$
Apply them to the entire difference in (5), using (4) and the literal representative on its right. This difference is antisymmetric on coefficients. Vanishing of those coordinates for an antisymmetric array is equivalent to vanishing of every moment below $K$, by triangularity on odd powers about the center. A solution over $R$ can be antisymmetrized by taking half its difference from its reversal. Consequently the test in these coordinates uses exactly the lattice generated by steps of
$$
       V_-(i)-V_-(n-1-i)
$$
on the even main progressions. There is one such progression per pair. Its step difference in degree $2j+1$ is a polynomial in $(2i-(n-1)+2p)^2$ of degree $j$ with leading coefficient $8p/(2j)!$, by differencing an odd polynomial at symmetric arguments. The centered labels here are nonzero and distinct up to sign modulo $p$. On one progression the sums of two centered arguments are units, so differences of their squares have exactly the valuations of the differences. The same proof gives a basis with $t$ nodes distributed as equally as possible among the $(p-1)/2$ progressions. Its index has exponent
$$
 E_-=t+\sum_a\sum_{j<t_a}\big(j+\nu(j!)\big)-\sum_{j<t}\nu((2j)!).
 \tag{7}
$$
These are lattice indices in the indicated coordinate spaces. No claim is needed about how much of either quotient the center columns generate.

Use the inverse of the basis matrix to reduce a vector to its residues. For a common denominator of valuation $e$, invert its unit part modulo $p^e$ and keep the numerators there. Two vectors agree exactly when these keys agree. Determinants, inverses, and keys cost polynomially many bits and operations in $K$ by the entry bounds and ordinary rational elimination. In a scan of the center use the usual subset recurrence, including or skipping one literal site (one pair under pairing). Track both counts up to $M$ and the group key. A sorted list with merging suffices, even without constant-time dictionary access. Time is bounded by the appropriate index times $p^{O(K)}$ since $n<2^{K+1}$. Legendre's estimate $\nu(j!)=j/(p-1)+O(\log(j+2))$ in (6)–(7) proves the proposition.

### 4. Input to realization

Choose $C$ passing (5) with $b\le M$. Set $d_a$ with sum $M-b$ and assign those numbers of actual minority sites arbitrarily for now. Under pairing choose equal $d_a$ on mate progressions and reversed sites, possible by parity and the small size of $M$. Require the signed total on $I_a$ to be $\sigma_{i_a}h_a$, where $h_a=|z_a|+d_a$. A preliminary $H_0$ puts this total at $i_a$ and uses the signed changes at all chosen off-main sites. Its sums on the two global parities agree with those of $J$.

By (5) there is an **integer** Laurent lift $H$ matching all Taylor data of $J$ below degree $K$, keeping those totals and literally those off-main sites. Indeed the correction lies in the lattice of main steps locally at $p$ by (3). At every other prime, same-parity differences of columns are in the local span, by approximation on a main progression of that parity. When pairing, work with the difference from the reversal, dividing by two only at $p$. At other primes use the expression on even sites minus its reverse since the even sums already agree. Local membership everywhere gives integer membership by a lattice basis. With pairing $H$ is antisymmetric, hence
$$
 U(H)=\sum_i \sigma_i i H_i=-H'(-1)=u_0,\qquad
                  u_0=(n-1)L/2.
 \tag{8}
$$

For the unpaired application we will arrange
$$
                    |U(H)-u_0|\le nD/K^{1000}.                       \tag{9}
$$
We record precisely the input used thereafter. Any such integer lift gives actual signs with the primary sums, retaining the chosen off-main sites. In the ordinary test there is a choice with neither reflection. We give the rounding and the changes to the realization argument of Part C.

Round on the main progressions at the local power $Q_p$ of Part C §3, while keeping the Taylor data **and** $U$. In Part C §7 include $U$ in the columns. For a dual functional integral on the step differences with step $2pQ_p$, its restriction on a progression is $P(i)+a\sigma_i i$ for a common polynomial $P$ of degree below $K$ and rational $a$. The finite logarithm in Part C (18) gives $P'(i)+a\sigma_i$ of cost $O(\log K)$ at $p$ on all main sites, meaning valuation at least $-O(\log K)$. A second difference logarithm gives the same cost on $P''(i)$. Interpolate $P''$ at $K-2$ sites split evenly up to one among the progressions. The denominator cost at a node on a progression with $h$ sites is at most $h-1+\nu((h-1)!)$ by counting the other nodes at that label and the valuations of local differences. Substitution of any main local coordinate gives at least $K/(p-1)-O(1)$ factors of $p$ in each numerator. Thus the local coefficient cost is at most
$$
                    K/(p-1)^2+O(\log K).
$$
Integrate twice locally, using the bound on $P'+a\sigma_i$ at a base point for the linear term. This gives the same bound on differences within one progression. Other primes cost nothing by step approximation. Hence transfers as in Part C §7 with this exponent are possible, including the $U$ constraint. Adding the negative reverse preserves the constraints for pairing. The error in the label sums is at most $p^{K/(p-1)^2+O(\log K)}$.

Use Part C §§9–10 for other primes with initial common step $2pQ_p$, where $Q_\ell$ is the largest power of $\ell$ at most $\lceil K/500\rceil$. For the active Taylor differences only $p$ can divide the index, by the two main parities and approximation. The alternating values on the moment kernel have no prime divisor outside $2,p$ by the same argument as in Part E §5. At five first force total zero for $F$ in each original label modulo three. This is consistent with $A$ because $6\mid n$. The frozen contributions are $O(p^{\rho K})$ per label. Thus the main correction in Part C §10 costs $o(D/K^{2000})$, and the derivative congruence and paired correction apply. The remaining rounding steps use only the active cells and preserve the derivative. Each main count is at least $D/4$. The largest steps, apart from polynomial factors, are bounded by $\max(2^{K/2},5^{K/4})$ at three and $\max(2^{K/2},7^{K/6})$ at five. This gives the local estimates of Part C (10) on the main progressions. Only the main support needs compression here.

Apply Part C §§12–17, with the following details because we have only main progressions active. The means on main sites have the sign of the desired change and magnitude between $h_a/(2m_a)$ and $2h_a/m_a$, where $m_a$ is the actual progression size. They keep the frozen changes, the main counts, the local class totals, the derivative and all ordinary moments through degree $K-1$ of $H$. Part C §12 starts from constant averages, corrects the class sums by local characters and then the moments by normalized shifted Legendre polynomials of positive degree. The frozen changes contribute $o(D/K^{2000})$ to the positive-degree sums and the alternating linear sum in the normalized variable, by their number $O(p^{\rho K})$ and the sup bound $2K$. This is absorbed by the second Gram correction. Pair the means by averaging when required.

For precision about the Fourier step, the random variables are the bits on the main progressions with these probabilities, paired by choosing on the first half and reflecting when required. Test only the ordinary moments and the main totals. The target subtracts the identical frozen terms on both sides. The modulus $M$ and threshold $V_1$ of Part C §17 apply since the complete target moments are those of $A/2$. For the characters of energy at most $V_1$, the centered residues $a(i)$ satisfy the stronger consequence of Part C (41)
$$
 \max|a(i)|\le K^{O(1)}D^{-1/2}
 \tag{9a}
$$
on the actual main sites. Every active progression here is a main one.

The local extension of Part C Lemma 5 is unchanged. For comparing two polynomial pieces on the active sites, the odd denominator cost in Part C (34) is now $\beta K+O(\log K)$ at $p$ with $\beta=p/(p-1)^2$ by the interpolation above before local substitution, applied after the finite logarithm, and zero at other odd primes. The binary bounds Part C (35) are unchanged. At five $\beta\log_2 5<.73$ suffices for all comparisons as in Part E §4. At three $\beta\log_2 3>1$, so we give the extra argument.

For a highest disagreement of degree $j\ge2$ in Part C (37) multiply the upper bound Part C (38) by $K^{O(1)}D^{-1/2}$. Indeed the Markov estimate there applies to a polynomial plus a constant on each comparison grid and uses only the grid supremum, now (9a). The common step $U$ there has $\log_2 U\le .01K$. The upper bound on the magnitude of the difference has strictly faster decay than the reciprocal denominator bound because
$$
 2(1-.01)+\tfrac14\log_2 3
   > 1+\tfrac34\log_2 3 .
$$
For $j>2$ the factor $(8jU/n)^j$ has at least the same decay, using $j\le K$. Thus no disagreement of degree at least two is possible. In degree one, across the two local parities of a single progression the odd denominator vanishes as in Part C §16 and the binary cost is at most $\lceil K/2\rceil+2$. At three the two remaining progressions have opposite global parity. **There is no further comparison of two distinct progressions of equal parity.** The two slopes can be written as a common slope plus an alternating slope.

We have thus obtained Part C (33). On the entire active progressions the small residue is one polynomial of degree below $K$, an alternating linear term, and constants and sums of the local periodic terms. This is precisely what the lift and the means match. As in Part C (39)–(42), the contribution of every such character has positive real part by (9a) and centering. The zero character contributes one and the total magnitude above the energy threshold before averaging is below $1/2$. With pairing, the extended row is antisymmetric on whole progressions by polynomial continuation on the comparison grids. The two half sums in the centering identity agree. The probability lower bound $1/(2M^{K+p-1})$ follows in either test. In the ordinary test a prescribed reflection has probability at most $\exp(-c_0D)$ by conditioning on the opposite parity to any main progression, for an absolute $c_0>0$. This proves the realization assertion of this section and completes the paired test.

### 5. One minority change

We give a placement argument for ordinary costs. Suppose $b<M$. Fix all but one of the minority changes on a noncentral label, leaving that one free on its full minority progression. For convenience put all $M-b$ such changes on this label. Work locally at $p$ with the main steps as in (3), now appending $U$.

We may change the $U$ target alone by any multiple over $R$ of
$$
      P=p^j,\qquad j=\lceil .76K\rceil\ (p=3),\quad
      j=\lceil .32K\rceil\ (p=5).
 \tag{10}
$$
In fact the dual calculation of §4 without local substitution gives a coefficient cost $(p/(p-1)^2)K+O(\log K)$ for $P''$ there, now using $Q_p=1$ and writing $P$ there for the dual polynomial only. Integrate once and compare $P'(i)+a\sigma_i$ on opposite parities. This gives the same cost for $a$, proving (10) by duality. The augmented steps have full rank since a polynomial cannot have opposite nonzero constant slopes on two infinite progressions.

In the local calculation one may put the remaining minority site initially at any index of its primary label, treating its sign as fixed even in a formal move to the other parity. A displacement $z$ divisible by $p$ then changes the required total $U$ by $2z$ modulo available main corrections. Indeed its Taylor change is canceled by the opposite signed move on the main progression by $p$-adic approximation. Opposite parities make the two $U$ changes add. Thus there is a fixed residue $B_0\bmod P$, independent of the last site $i$, such that the target
$$
               u_*=u_0+qN
 \tag{11}
$$
is attainable locally whenever
$$
              2i\equiv u_* - B_0\bmod P .
 \tag{12}
$$
To obtain $B_0$, take the $U$ of any local Taylor lift with one initial site and subtract twice that index. At every other prime $J$ has $U(J)=u_0$ by antisymmetry. The difference of $J$ from the preliminary lift has zero sum on each parity, and so is a sum of same-parity differences. Approximate each difference by a main difference as in §4, now with the $U$ column included. The polynomial $(1-X^2)(1-X)^{K-1}$ has both parity sums zero, vanishing Taylor data and $U=-N$. This allows every indicated $q$. Hence (12) gives an integral lift and the chosen site must now actually have the minority parity.

At five choose $q$ of size at most five to satisfy (12) modulo five on the label. The actual choice including parity has spacing $2P$, leaving more than $M$ choices. At three we give the full spacing argument since $P>n$. Choose $q_0\in\{0,1,2\}$ to give (12) on the label modulo three. Let $\epsilon$ be the required parity of $i$. There is $r_0\in\{0,1,2,3\}$ such that
$$
 2i=u_0-B_0+q_0 N+r_0P+4rP+3q'N
 \tag{13}
$$
automatically has residue $2\epsilon$ modulo four. In this formula replace $u_0-B_0$ by its least residue modulo $P$, rechoosing $r_0$ accordingly. This normalization keeps $q=q_0+3q'$ small.

For large $K$, if $\|\,\cdot\,\|$ denotes distance to the nearest integer, then
$$
                   \lVert\frac{4P}{3N}\rVert\ \ge\ 3^{-.05K}.
 \tag{14}
$$
Otherwise apply the [Subspace Theorem, Evertse, Theorem 1.1 and the two-dimensional example following it](https://pub.math.leidenuniv.nl/~evertsejh/dio2011-padicsubspace.pdf#page=1) to $x=4P$, $y=3aN$ with $a$ the nearest integer. The forms are $x,x-y$ at infinity and $x,y$ at two and three. Their product in absolute values is $O(|x-y|/N)=O(3^{-.05K})$, using the two prime powers. Dividing by the common divisor to make primitive pairs does not increase this product. The height is at most $3^{.8K}$, so infinitely many exceptions would lie on finitely many lines. As $y/x\to1$ this forces equality eventually, impossible at two.

On the unit circle, consecutive multiples of $4P/(3N)$ through $\lceil3^{.05K}\rceil+1$ cover every open arc of length $>1/2$. Indeed take the signed step of absolute value $\delta$ in $[3^{-.05K},1/2]$ and go through $\lfloor1/\delta\rfloor$ steps. Apply this also after any translation. For each of $M+1$ consecutive disjoint blocks of this many trials, choose an $r$ making (13) lie in $[0,2n)$ for some $q'$, using $2n/(3N)\ge 2/3$. The indices so obtained are distinct since the period in $r$ modulo $3N$ of $4rP$ is $2^{K-2}$ and we use only $O(3^{.23K})$ trials. One avoids every occupied minority site. Moreover
$$
      |q|=O((1+3^{.23K})P/N+1)=o(D/K^{1000}).
$$
Here $.23+.76-\log_3 2<1/2$. This gives (9). Section 4 finishes the proof whenever even one minority change is available.

### 6. Equality at five

It remains at five to cover the ordinary test at $w=6$ when $b=M$. We explain why the input to Part E Lemma 2 can be obtained from (5) without assuming a sign word. As there, let $Q$ be the largest power of five at most $4K$ and $M_Q$ the unrestricted norm minimum on that cycle with the required parity.

First, $n\ge N+M_Q-4K$. Indeed, apply the rounding proof of §4 to the integer lift, with local size $Q/p$ and no requirement to change $U$. In each fine label on a main progression the rounded signed total has the main sign, since $h_a/(Q/p)$ dominates the error. The norm on projecting $H$ to size $Q$ is therefore at most $L$, including the chosen center. Hence the projection of $A-2H$ has norm at most $2L+Q$ and is admissible. If $n>N+M_Q+K^{10000008}$ we are already done by Part E (5). Otherwise Part D (21) holds.

Write $Z$ for the union of **all** sites in the four main progressions and the finite $C$. Use the following two facts.

1. For a polynomial $P_0$ of degree at most $\lfloor(K-2)/2\rfloor$ the minimum valuation on $\mathbb Z$ is at least its minimum on $Z$ minus $o(K)$, uniformly.
2. There is a site of each parity in $C$.

For the first apply the alternating rectangular test Part D (16) at stride one. The endpoint loss is $o(K)$ by Part D (25) in the window just proved. The only step needing attention is the bilinear identity. For every polynomial of degree below $K$, summation against $A$ equals summation against $2H$ because the Taylor moments agree. If an integral-valued polynomial takes values divisible by a specified power of five on $Z$, then its product with any integral-valued test polynomial of complementary degree has the same divisibility there. Summing with the integer coefficients $2H_i$ proves the identical contradiction used in Part D (16), even for Laurent support. For the second fact, if $C$ were empty, apply the first with $P_0(Y)=\prod_{a\ne c}(Y-a)^{\lfloor(K-2)/8\rfloor}$. This has a unit value over $c$ and valuation linear in $K$ on the main sites. Thus $C$ is nonempty, and its signed sum is zero.

These are precisely the two support properties used in Part E §§5–10, where the letter $Z$ there came from actual changes. Use only the four main progressions as active cells. With $d$ as in Part E §5 the argument changes $U$ in steps $d\,2^{K-1}5^{\lceil .248K\rceil}$, keeping all Taylor data, main totals and center counts. Movement of the individual frozen sites by multiples of $d$ stays on their required labels and parities. For the placement at the end of Part E §10 each site has at least $\lfloor n/(d5^{\lceil .32K\rceil})\rfloor$ choices. This dominates $|C|=O(5^{.06K})$ since $.32+.06<\log_5 2$ and $\log d=o(K)$. Thus one can still place them without collisions. All uses of main sites in the local span permit arbitrary integral coefficients. The displayed step is $o(nD/K^{1000})$, so round to (9) and apply §4. This completes the proof at five.

## Part G. Interpolation and finite boundary states

### 1. Statement

Fix a prime $p$. Write $R=\mathbb Z_{(p)}$, $\nu=\nu_p$ and say cost $c$ for valuation at least $-c$. Take $1\le r\le K$ with $r$ fixed for the complexity statement. There are disjoint integer classes $I_i$ modulo $p^{d_i}$ of maximum depth $D=O(\log(2K))$. We assume at least one class. Use the actual sites of a finite progression within each, at least $K$ consecutive in that progression, with step of valuation $d_i$. One can equivalently use every integer in the class, with finitely supported coefficients. Indeed degree below $K$ gives integral Newton interpolation on each progression for arguments integral at $p$.

Given $b\in R^K$, seek coefficients $H_x\in R$ on these sites with
$$
 \sum_x x^h H_x=b_h\quad (0\le h<K),\qquad
 T_i=\left(\sum_{x\in I_i}x^h H_x\right)_{0\le h<r}\in\mathbb Z^r.
                                                                    \tag{1}
$$
Each $T_i$ must lie in an input integer box (one finite interval per coordinate). We may also give allowed residues of $T_i$ modulo a common positive integer $q\le (2K)^{O(1)}$. Single points and dependent residue conditions within a label are allowed.

**Theorem 1.** There is an exact deterministic test with bit cost
$$
            2^{O(\log^2(2K))}\operatorname{poly}(\text{input bits}).
                                                                    \tag{2}
$$
It can also return the chosen $T_i$ and coefficients on $K$ sites per label. All constants in the powers are fixed as above. No asymptotic threshold or external sign theorem enters (2).

The proof uses the elementary projection and shortening rule for finite abelian groups. See [Forney and Gluesing-Luerssen, v2, pp. 4–8](https://arxiv.org/pdf/1203.3115v2#page=4) for the corresponding state spaces on a tree. We give the argument below. The new estimate here is for the size of those state spaces in (1). We track the interpolation errors explicitly, including the dependence on depth. We do not assume any estimate on ranks of the restrictions.

### 2. Coordinates on the tree

Take the residue tree of the classes, viewed as leaves. Keep unary vertices. Depth $d$ corresponds to agreement modulo $p^d$. Use the following rational weights. At each leaf put $R_i=1/(p-1)$ and at an internal vertex put
$$
 R_u=\left(\sum_{w\text{ child of }u}\frac1{1+R_w}\right)^{-1}.
$$
With $a_{\rm root}=1$, put $a_w=a_u R_u/(1+R_w)$ and $\pi_u=a_u R_u$. Thus the child weights sum to the parent weight and $\pi_w=\pi_u-a_w$. Write $\rho=\pi_{\rm root}$. All these computations have polynomial bit cost. For instance the numerators and denominators in the upward recursion have bit lengths at most the sum of the corresponding child pair-size bounds plus a constant per edge by clearing the displayed denominators. The downward products also have polynomial length.

Write $T_u$ for the sum of $T_i$ at descendant leaves, including the vertex itself if a leaf. The root vector is fixed by $b$ and must be integral. At each internal vertex $u$ designate one last child and take as independent coordinates
$$
                 X_{u,w}=T_w\qquad(w\text{ other child}).          \tag{3}
$$
The last child is obtained by subtraction. For the homogeneous problem with $b=0$, let $L$ be the image in (3) over $R$, before imposing boxes, residues or ordinary integrality. Put
$$
 \ell=\lceil\log_p(2K)\rceil,\quad A=D+\ell+2,\quad B=40rA,\qquad
 l_u=\max(0,\lfloor K\pi_u\rfloor-B),\quad
 g_u=\lceil K\pi_u\rceil+B.                                         \tag{4}
$$
The following estimates are central to the test.
$$
            \bigoplus_{u,w}p^{g_u}R^r
                 \ \subseteq L\subseteq\
            \bigoplus_{u,w}p^{l_u}R^r.                              \tag{5}
$$
Reduce $L$ modulo the left side to get a subgroup $C$ of a product of cyclic groups. At any vertex $v$ partition the coordinates into those **at and below** $v$ and all others. For this partition $A_1,A_2$ put $C_j$ equal to the subgroup supported only on $A_j$. We will prove
$$
                         |C/(C_1+C_2)|\le p^{O(B^2)}.               \tag{6}
$$
In (5) there are only $O(B)$ uncertain digits per coordinate. Taking them independently over all vertices would still be expensive. The gain comes from (6).

### 3. Interpolation estimates

Order the leaves by a depth-first traversal. Round the cumulative sums of $K a_i$ down to integers and take successive differences. This assigns $K$ nodes in total and gives each subtree a count $n_u$ differing from $K a_u$ by at most one. Inside leaf $i$ take $n_i$ consecutive points at spacing $p^{d_i}$, starting at an integer representative. They may be outside the supplied progressions by §1. Write $Z$ for the set of nodes and $G(X)=\prod_{z\in Z}(X-z)$. For any $x$ on the support and any node $z$,
$$
        \nu G(x)\ge K\rho-3A,\qquad
        \nu G'(z)\le K\rho+3A.                                      \tag{7}
$$
Indeed at $x\in I_i$ the cost in positive valuations is at least the sum of the subtree counts along its path excluding the root, plus $\nu(n_i!)$ within the leaf coordinate. At $z\in I_i$ remove the node itself, using $\nu((n_i-1)!)$ as an upper bound for the additional contribution. Now $\nu(m!)$ differs from $m/(p-1)$ by at most $\ell+1$ for $m\le K$, and the potentials telescope. The same rounding for the path to $u$ of depth $d$ gives
$$
       \lvert\sum_{j=1}^d n_{u_j} - K(\rho-\pi_u)\rvert\le d,        \tag{8}
$$
where $u_j$ is its depth-$j$ ancestor.

By Lagrange interpolation, a polynomial $P$ of degree below $K$ with node values of cost $c$ has coefficients in the coordinate $X=x_u+p^dY$ at $u$ of cost at most
$$
                         c+K\pi_u+5A.                               \tag{9}
$$
Here $x_u$ is any representative. Each cardinal numerator gains the path sum in (8) less at most $d$ powers in every coefficient, and (7) bounds the denominator.

We will also need cancellation on a **whole** child $w$ of $u$. Put $h=\operatorname{depth}(u)$. Let $f$ have a power series in $(X-x_w)/p^h$ of coefficient cost $c$, converging on $w$. For such series,
$$
 \nu\sum_{z\in Z\cap w}\frac{f(z)}{G'(z)}
         \ \ge\ -c-\sum_{j=1}^h n_{u_j}\ \ge\ -c-K(\rho-\pi_u)-D .
                                                                    \tag{10}
$$
For an empty child sample the sum is zero. Otherwise divide $f$ by the factors of $G$ outside $w$. The reciprocal factors have scaled series of cost $\nu(x_w-z)\le h$ apiece, by geometric expansion. The displayed sum is the divided difference of this quotient on the $n_w$ nodes. In the scaled variable, the arguments are multiples of $p$ and a divided difference of a monomial is integral at such arguments. This follows by reducing the monomial modulo the monic node polynomial and taking the top coefficient of the remainder. For a series use convergence and the fixed finite divided difference. Returning to $X$ loses $h(n_w-1)$ digits. Together with the external factors this costs exactly $\sum_{j=1}^h n_{u_j}-h$ digits at most, proving (10). All uses of series here can equivalently be made modulo arbitrarily large powers of $p$.

### 4. Proving (5)

For the right inclusion interpolate $x^j\chi_w$, where $\chi_w$ is the indicator of the subtree at $w$, for $0\le j<r$ on $Z$. At $x$ outside $w$, the interpolant is
$$
             G(x)\sum_{z\in Z\cap w}\frac{z^j}{(x-z)G'(z)}.
$$
Since $x$ is outside, the numerator function $z^j/(x-z)$ has a scaled series as in (10) of cost at most $h$. By (7) and (10) the interpolant is zero modulo $p^{l_u}$ if $l_u>0$. At $x$ in $w$ use the same estimate on the complement, partitioned into siblings along the path from the root to $w$. Those siblings have parent potentials at least $\pi_u$. The interpolant there agrees with $x^j$ to the same precision because interpolation reproduces the global polynomial $X^j$. Pair with the homogeneous $H$ to conclude. At $l_u=0$ use ordinary membership in $R$.

For the other direction consider any rational functional integral on $L$, with a vector of $r$ coefficients per coordinate (3). Equivalently it tests (1) with a polynomial $f_i$ of degree below $r$ on each leaf, formed by adding the coordinate polynomials on the path through nonlast children. The coefficient polynomial belonging to $(u,w)$ is the difference of $f_i$ on two leaves under $u$, obtained by following last children down from $w$ and from the last child of $u$.

Integrality on $L$ is equivalent to existence of a single rational polynomial $P$ of degree below $K$ with
$$
                            P(x)-f_i(x)\in R\quad(x\in I_i).          \tag{11}
$$
In fact the test is integral on the kernel of the global moment matrix. Over $R$ this kernel is a direct summand, since the image is free. Extend the integral functional from the kernel to the site module and subtract the extension. What remains is in the rational row span. This proves (11) on any $K$ consecutive sites per progression and hence on the entire classes by Newton interpolation. Conversely (11) implies integrality on the kernel.

If a polynomial of degree below $K$ takes values in $R$ on $I_i$, its $j$-th derivative has cost at most $j(d_i+\ell)$ on that label. Use $p^{d_i}\partial=\log(1+\Delta_{p^{d_i}})$ and its powers, which truncate, with denominators at most $K$ per factor. Consequently $P^{(r)}$ costs at most $rA$ everywhere on the support. By (9), in the coordinate at $u$ all coefficients of degree at least $r$ of $P$ cost at most $K\pi_u+(2r+5)A$, integrating $r$ times. At any point of a leaf under $u$, derivatives through order $r-1$ of $P-f_i$ have cost at most $rA$. Subtract the high part of $P$ in the scaled coordinate. Taylor expansion of the remaining polynomial of degree below $r$ around this point, then undoing the scaling, shows that the difference between $f_i$ and the low part of $P$ there has ordinary coefficients of cost at most
$$
                         K\pi_u+(4r+6)A.                            \tag{12}
$$
Indeed translation in the scaled variable is integral, factorials cost at most $r\ell$ and undoing the scaling costs at most $rD$. Thus (12) also bounds each difference of two leaf polynomials below $u$. This proves the left inclusion by duality over $R$. For instance diagonalize a generating matrix by least-valuation pivots. A vector not in the module is separated by a rational functional integral on it. The bound also rules out deficient rank.

### 5. The information across a cut

Consider the character group $C^\perp$ in the ambient dual, using dot products in $\mathbb Q/R$ on the $p$-primary parts. This pairing is perfect on the finite factors with denominators $p^{g_u}$. Every member is represented by (11). The left side of (6) is unchanged on passing to $C^\perp$. Indeed it equals the order of the projection of $C$ to $A_1$ divided by the order of the subgroup of $C$ supported there. Annihilators interchange projection and supported subgroup, as follows directly by extending a test by zero.

Take a proper vertex $v$ of depth $\delta\ge1$ with representative $b$. We show that two lists of $O(B)$ residues of $O(B)$ digits suffice to distinguish the cosets for the dual in (6). The data need not be unique. For a test represented by (11), write each node value as $f_i(z)+c_z$ with $c_z\in R$ so that interpolation gives $P$. Split the test polynomial by its coordinates (3) at and below $v$, and those outside. Write $f=f_1+f_2$ for the resulting functions on the leaves. Then $f_1$ vanishes outside $v$ and $f_2$ is a common polynomial on $v$. Subtract that polynomial globally from both $f_2$ and $P$. This changes no homogeneous test, and now $f_2$ vanishes inside $v$. Split $c_z$ into the corresponding two sides by where $z$ lies. Let $P_1,P_2$ be the two interpolants of these data, with zeros on the other side. They add to the adjusted $P$.

On its own side each $f_j$ is a sum of polynomials supported on children $w$ lying on that side. The piece at $w$ costs at most $g_u$ in its coefficients, with $u$ its parent. For $f_1$ this follows from the coordinate description. For $f_2$, a term whose support contained $v$ now occurs with opposite sign on the complement of its old support. Split this complement into the siblings along the path. Their parent potentials are at least the old parent potential.

For $z$ on its own side put $y_z=(f_j(z)+c_z)/G'(z)$, and consider the coefficients for $i\ge0$
$$
 U_i=\sum_{z\text{ inside }v}
       \frac{y_z(z-b)^i}{p^{(\delta-1)(i+1)}},\qquad
 V_i=-\sum_{z\text{ outside }v}
       \frac{y_z p^{\delta i}}{(z-b)^{i+1}}.                        \tag{13}
$$
At $x$ outside, $P_1(x)/G(x)$ uses the $U_i$ multiplying $(p^{\delta-1}/(x-b))^{i+1}$. At $x$ inside, $P_2(x)/G(x)$ uses the $V_i$ multiplying $((x-b)/p^\delta)^i$. The multipliers are integral at $p$ in both cases. These geometric formulas apply off the nodes. At a node on the receiving side the interpolated value is zero anyway.

Both coefficients in (13) have valuation at least
$$
                        -\lceil K\rho\rceil-2B+i .                 \tag{14}
$$
For $c_z$ alone this follows from (7). For a term of $f_1$ supported on $w$ use (10) with its parent of depth $h\ge\delta$. In the scaled variable, $(z-b)^i$ has every coefficient divisible by $p^{\delta i}$. The additional cost after the denominator in $U_i$ is at most $\delta-1-i$. For a term of $f_2$ on $w$, $b$ is outside $w$ so $\nu(z-b)=j\le\min(h,\delta-1)$ there. The scaled series of $p^{\delta i}/(z-b)^{i+1}$ costs at most $j-i$. In both cases (10) absorbs the parent potential part of $g_u$, leaving (14).

Retain $0\le i<4B$ in the two lists, modulo $p^{-\lfloor K\rho\rfloor+B}R$. By (14) this costs $O(B^2)$ digits. By (7) and (14), equal lists give equal cross values of the interpolants modulo $R$ everywhere on the receiving side. Take the difference of two such dual tests and their decompositions. Now $P_1$ is integral on the outside and $P_2$ on the inside. By (11) the inside test and the outside test separately satisfy (11), each with its own interpolant. Adding back a common polynomial to the outside test if necessary does not affect validity. Their difference in the original comparison thus belongs to the sum of supported dual subgroups. Choosing a representative for every coset proves (6).

### 6. The test

First solve the global linear equations for $b$ over $R$, ignoring the leaf conditions. Use $K$ consecutive sites per progression. Reject on failure or a nonintegral first $r$-tuple at the root. Otherwise project one solution to (3) and call it $X^0$. The exact condition on any integer tree with the right root vector is
$$
             X-X^0\bmod (p^{g_u})_{u,w}\ \in C .                    \tag{15}
$$
This follows from the left inclusion in (5), lifting the residual one coordinate at a time. In particular any prospective sum $T_w$, for **every** child of $u$, has a fixed residue modulo $p^{l_u}$ from $X^0$ by the right inclusion. This includes the last child by subtraction, since the incoming sum at $u$ is fixed to at least that precision.

Set $Q_u=q p^{g_u}$. For a subtree at $v$ with parent $u$, record

* the total $T_v$ modulo $Q_u$,
* the class of the restriction of the word in (15) to the coordinates at and below $v$, modulo the subgroup supported there.

Only projected restrictions of members of $C$ are used. Thus the second entry has at most $p^{O(B^2)}$ possibilities by (6). The first has at most $(Q_u/p^{l_u})^r$ possibilities by (5), since $p^{l_u}\mid Q_u$. Use the exact target at the root and the trivial class there. A leaf has no internal coordinate.

Call a tuple of a parent state and its child states compatible if one member of $C$ can give all their classes and the local coordinates (15) at the vertex, obtained from the nonlast child residues. Check also addition of the total residues modulo $Q_v$ at a vertex $v$. The incoming modulus is a multiple of this by (4). Compatibility uses no interval test yet. These conditions suffice for gluing the group data. Start with a witnessing member of $C$ at the vertex. For each child replace its restriction by the desired restriction from the child calculation. Their difference lies in the supported subgroup on that child, preserving all other coordinates and the class reported at the vertex. Induct. At the root the word is in $C$. This proves sufficiency as well as necessity.

All linear algebra and state operations here use only elementary finite group computations. One obtains generators of $C$ by solving the homogeneous equations on the sites over $R$ and projecting. For a state, projection is by deleting coordinates and the supported subgroup is obtained by imposing zero in the complementary projection. Form their quotient by adjoining the projected generators successively, retaining representatives modulo the supported subgroup. Equivalently enumerate from zero by adding the generators, identifying two representatives by subgroup membership. Compatibility asks for membership in a projection with the local coordinates fixed and the supported subgroups allowed in the state comparisons. All these conditions are systems of linear congruences, which can be solved by adding modulus columns and using least-valuation pivots over $R$. Pivot ratios and unreduced solution bases can be kept of polynomial bit size by using minors of the original matrices in each elimination. For instance take the pivot columns in order in the original matrix, solving for their coefficients on the selected rows by determinants. Choose **minimum valuation** in each remaining matrix, so nonpivot columns have integral pivot coordinates. This supplies a kernel basis by setting each free variable in turn to one. Finite coordinates and subgroup generators are reduced after each operation. Membership in (15) only uses the $p$ part, even if $q$ has other primes. Thus enumeration and compatibility, including all tuples at a vertex of degree at most $p$, fit (2).

### 7. Exact intervals

For each state keep the possible totals, represented by a union of boxes with the common incoming step $Q_u$ in every coordinate, on the given residue. At a leaf intersect its box with the residue and test the allowed residues modulo $q$. At an internal vertex $v$, for each compatible tuple and one box per child, sum the child boxes. In each coordinate the sum is an entire interval at step $Q_v$ because the steps are identical. Intersect with the incoming residue modulo $Q_u$. This again gives a box of the required form. At the root test membership of the required vector in the sum. This also covers a unary node. For a single leaf at the root test its vector directly.

It suffices to keep one copy of each box. Indeed at any nonempty box at $v$, each lower endpoint differs from the sum of corresponding leaf lower endpoints by at most
$$
                   (\text{number of vertices at and below }v)Q_u .
$$
Each rounding loses less than its incoming step and these steps decrease weakly down the tree. The bound also holds for upper endpoints. On the fixed grid of the state this gives polynomially many possible endpoints in each coordinate, even when the integers have far more bits than $K$. With $r$ fixed, this bounds the number of boxes by a polynomial. There are at most polynomially many vertices. This proves (2). Retain back pointers to recover the vectors by distributing individual coordinate sums among the matching intervals. Solve (1) with these fixed data to return coefficients.

The accounting also allows $r$ to vary. With fixed $p$, depths $D$ and $\log q$ of order $O(\log(2K))$, the bounds above give $2^{O(r^2\log^2(2K))}$ times a polynomial in the input bits. The extra endpoint and projection costs are within this bound.

## Part H. Minimizing the cyclic cost

### 1. Cyclic minimization

Fix an odd prime $p$. Let $B=p^D$ with $D\ge1$, $D=O(\log(2K))$, $K\ge1$. Use an integral list $S$ on the $B$-cycle and its polynomial interchangeably. Require
$$
                 S\in (1-X)^K\mathbb Z[X]/(X^B-1),\qquad
                 S_i\equiv e_i\bmod 2 .                                 \tag{1}
$$
The ideal notation means a multiple in the quotient. Optionally require particular integer totals in each class modulo $p$. For given integer targets $a_i$, minimize
$$
                         \sum_i|S_i-a_i|.                               \tag{2}
$$
For the paired version also impose $S_{-i}=-S_i$, with $a_{-i}=-a_i$ and $e_{-i}\equiv e_i\bmod2$. Rotate the fixed label of any given reversal to zero. Reject a paired problem if the supplied primary totals are inconsistent with the pairing.

**Theorem 1.** There is an exact deterministic algorithm returning infeasibility or a minimum and an attaining list, of bit cost
$$
                    2^{O(\log^2(2K))}\operatorname{poly}(\text{input bits}).
                                                                         \tag{3}
$$

To see the equivalence with Part G, take all the $B$ classes, $r=1$, all global moments zero through degree $K-1$. Any polynomial representative divisible by $(1-X)^K$ gives the required class sums. Conversely a finitely supported representative over $R=\mathbb Z_{(p)}$ with these moments is divisible by $(1-X)^K$ over $R$ by monic division, shifting by a monomial if necessary. Its reduction has sum zero. In the integral quotient let $I=(1-X)$, the sum-zero subgroup. Since $B I\subset I^2$ by expanding $X^B-1$, the quotient $I/I^K$ is killed by $B^{K-1}$. Hence divisibility after localizing at $p$ suffices for integral $S$. This proves the equivalence before imposing parities or pairedness. Pairing is required on the sums only.

### 2. Storing costs

Use the full low-digit tree in Part G. For each vertex $v$ write $T_v$ for the sum below it, counting itself at a leaf. The root has total zero. The potential at depth $j$ is $p^{-j}/(p-1)$. At a nonroot vertex retain the residue of $T_v$ modulo $Q=2p^{g_u}$, where $u$ is its parent and $g_u$ is from Part G (4). Retain as well the boundary state for the coordinates at and below $v$, **excluding** the entering edge. In detail the state is the vector inside with zeros outside, reduced modulo the homogeneous lattice $L$ of Part G. Restrict it to possible reductions of projections of $L$. There are at most $p^{O(\log^2(2K))}$ by Part G (6). The incoming residues number at most $2p^{g_u-l_u}$, using Part G (5) for $T_v$, also on a last child by subtraction up to the root. All child incoming steps are equal and divide $Q$.

For an ordinary state with any completions inside its subtree, every total $x$ on the incoming residue occurs locally. Changing just one leaf by a multiple $h$ of $Q$ attains the new total with cost increase at most $|h|$. This preserves parity and all interior states by Part G (5). The primary conditions will be imposed only at the root. We represent the exact conditional minimum on this progression by a finite table of points $(s,c_s)$ giving
$$
                             \min_s(c_s+|x-s|).                           \tag{4}
$$
Each point carries an attainable list at $s$ costing at most $c_s$. A provisional charge for shifting a leaf can exceed the resulting cost. Equality holds for the minimizing reconstruction since a strictly cheaper witness would contradict the envelope formula. Empty tables are permitted.

At a leaf the residue fixes parity. On a match take the closest point on either side of $a_i$ on that progression, with its actual cost. These one or two points give (4). At an internal vertex, enumerate compatible child states. Add their partial vectors with the coordinates of the current split, computed from the child residues, then reduce modulo $L$ and check the boundary condition as in Part G §§6–7. Require the child residues to add to the incoming residue modulo their common step. Changing representatives inside the child states does not affect the computation. Conversely these tests give exactly the required interior state and the root finally requires zero reduction.

For any such combination take sums of one table point per child, in both coordinates. This is the infimal convolution on the common child grid. Indeed the absolute adjustments cost at least the absolute value of their sum, and one child can take the entire adjustment. Now restrict each total $s$ to the desired incoming residue by taking the nearest allowed points on either side and adding the distances to the cost. The points are on the child grid by compatibility. This gives (4) exactly on the new progression, by the triangle inequality with equality through one of these two points. Unite the tables over compatible choices and discard all but the least cost at a given total.

Each point total differs from the sum of corresponding leaf targets by at most $Q$ times the number of vertices in this subtree. This follows by induction since each rounding costs less than its step. Thus the number of different totals at one state is polynomial. The record of choices and adjustments supplies a minimizing list and has polynomial bit size. The ordinary root uses the same combination with total zero, or evaluates each child function at the required primary total after checking the residues and total zero. This last operation is done before the primary totals can be forgotten.

### 3. Reflection

A pair of different subtrees maps bijectively onto each other under negation, which matches children with children. Store a joint state with two boundary states, totals $x,-x$ and one copy of the cost, on the first member. The step sizes match. Apply the same construction at the same time to both members, checking **both** boundary states separately with the actual ordering of their children. On a shift of one leaf also shift its mate oppositely. The approximation by (4) is exact for the first cost by the previous proof, and the total cost is twice this one. This construction needs no permutation rule for the chosen last child of a split.

At the unique fixed vertex at a depth the total must be zero. At a fixed leaf test parity and take value zero. At another fixed vertex combine its fixed child and the other child pairs. The residues and states still determine the parent check. Conditional on the chosen states, minimize separately on each pair by taking its least stored cost twice, or evaluating at a given primary total twice at the root. No sum is left over since pairs cancel. The fixed child's cost is included once. This gives exactly the reflected optimum.

All combinations have fixed arity, with at most two copies of a state per subtree. This and the bounds of Part G prove Theorem 1.

## Part I. Realizing counts on selected classes

### 1. Statement

Let $v=\nu_2(n)$ be sufficiently large,
$$
 T=2^v,\qquad K=T-1,\qquad N=2^K,\qquad
 p\in\{3,5\},\qquad D=p^{T/(p-1)-1},\qquad \ell=\lceil\log_p(2K)\rceil .
$$
We take $N\le n<2N$ and the odd branches of Part F §1 through its cutoff (1),
$$
       n\le N+wD+p^{\gamma K},\qquad
       \gamma=.18\ (p=3),\quad .06\ (p=5).
$$
Here $p=3$ if $3\nmid n$, otherwise $p=5$ with $5\nmid n$. Put $c=(n-1)/2\bmod p$. Choose one of the following rows $\omega$ in order starting at $c$, or its negative.
$$
\begin{array}{c|c|c|l}
p & n\bmod 10 & w & \omega\\\hline
3 & * &2 &(0,1,-1)\\
5 &\pm2&6 &(0,-2,1,-1,2)\\
5 &\pm4&8 &(0,-3,-1,1,3),\ (0,-1,3,-3,1)
\end{array}
$$
This concerns the rows with a zero. The separate unrestricted weight-eight comparison in Part F remains available.

Write $\sigma_j=(-1)^j$, $A(X)=\sum_{0\le j<n}\sigma_jX^j$, $F=A-2H$. Each change to alternation puts $H_j=\sigma_j$, other sites have $H_j=0$. Require $F(-1)=N$ and class sums $D\omega$. Thus $L=(n-N)/2$ changes are needed. At each $a\ne c$ put
$$
 z_a=(\sum_{j\equiv a\bmod p,\,0\le j<n}\sigma_j-D\omega_{a-c})/2.
$$
Use $|z_a|$ changes on the progression above $a$ of parity sign $\operatorname{sign}z_a$, the **main**, with none on the opposite parity. The two main signs occur. The center consists of the positions above $c$. Here use $M=(L-\sum_{a\ne c}|z_a|)/2$ changes of each parity. Assume these integer budgets are valid, so $M\le p^{\gamma K}$.

In the center leave a nonempty collection of disjoint full residue classes $I_i$ modulo $p^{d_i}$ for filling, $d_i=O(\ell)$. Outside them prescribe the center changes literally. Inside prescribe just their counts $B_i^+,B_i^-$ at even and odd sites respectively. Use
$$
  z_i^*=B_i^+-B_i^-,\quad B_i=\max(B_i^+,B_i^-),\quad
  C=\sum_i(B_i^++B_i^-).
$$
Check both budgets against this prescription and require changes of both parities in the collection as a whole. In the paired test require the classes to match under $j\mapsto n-1-j$, all counts to match with signs interchanged and the exterior to be paired.

On the tree of these classes and all mains, ignoring parity, take weights, potentials and root value $\rho$ as in Part G §2. Explicitly put resistance $1/(p-1)$ at leaves. At each internal vertex use
$$
 R_u=\left(\sum_{w\text{ child}}\frac1{1+R_w}\right)^{-1}.
$$
Send one unit from the root, splitting at each branch proportionally to the summands. Potential is incoming weight times resistance. Write $\lambda_i$ for the weight reaching $I_i$, $\theta$ for the weight reaching the center, and set
$$
 h=\max_i d_i+5\ell,\quad A_*=h+\ell+2 .
$$
Use the following sufficient thresholds, with no attempt to reduce the polynomial factor.
$$
\begin{aligned}
 &B_i\ \ge\ s_i=p^{\lceil\lambda_i K/(p-1)\rceil+1000A_*}\qquad\text{for all }i,\\
 &\theta\ge .16\quad(p=3),\qquad
 \theta\ge .05\quad(p=5,\text{ ordinary only}).
\end{aligned}
\tag{1}
$$
Full coverage has $\theta=1/p$ even with unequal refinements.

**Theorem 1.** With these hypotheses the necessary and sufficient test for the existence of a word of order at least $K$ with the data is the following. Seek a lift $H$ over $R=\mathbb Z_{(p)}$ satisfying
$$
  (1-X)^K\mid A-2H,\qquad
  \sum_{j\text{ on main }a}H_j=z_a,\qquad
  \sum_{j\in I_i}H_j=z_i^*.                                            \tag{2}
$$
Use the literal exterior changes, the mains and the selected classes, with the remaining coefficients zero. Impose no parity, size or pairing conditions on the coefficients within a selected class, or on coefficients within a main. Take the actual interval. This is a linear test of polynomial bit cost in $K$ and the supplied data. One may give the exterior by a list of disjoint finite progressions in the permitted sites.

Order is exact. The ordinary test also suffices to exclude both reflections in the constructed word. The paired test gives negative reflection. On a pass the log number of different fillings of the selected center classes that extend in the requested way is
$$
            \frac{C}{f}\log(n/C)+O(C\log K),\qquad
            f=1\text{ ordinary},\quad f=2\text{ paired}.              \tag{3}
$$
These conclusions concern existence with the data. There is no assertion that an arbitrary length admitting the order has such a description, or that every shortest witness has a symmetry.

Necessity is immediate. The polynomial bit statement follows by using the first $K$ moments and $K$ consecutive members of each available progression, by Newton interpolation as in Part G §1. The input sums use ordinary power sums, and splitting progressions by parity suffices for alternating signs. Exact order follows by reduction modulo two. We prove sufficiency next.

### 2. First sums and the derivative

In every selected class designate a majority parity $\tau_i\in\{1,-1\}$, breaking ties compatibly across a pair. The other changes there are called minority changes. In a fixed class of the paired version both counts agree. We use both progressions there as active, sampling just the even one and reflecting it. Elsewhere only the majority progression is active.

Place the minority changes on the nonfixed labels at distinct sites in $[n/4,n/3]$, except for a possible single reserved change in the ordinary version. With pairing, make the choices on one of two mate labels and reverse them on the other. The reserved change, if used, starts at an available position nearest the midpoint. These placements all fit since the steps are polynomial and $p^{\gamma K}=o(n/K^b)$ for every fixed $b$. Subtract the placed coefficients and represent all remaining moments on the active progressions, preserving the totals. Within one label this is allowed over $R$ by Newton interpolation even on one parity, since $p$ is odd.

With pairing, take the negative-reverse average of the lifted coefficients, preserving the moment equalities by the grade $n-1$ symmetry of $A$. At a fixed label install any $B_i$ positive units on even sites and their negative reverses first. Represent the remaining moments of net mass zero there over the even progression and take the negative-reverse average again. This gives the prescribed separate signed totals on both parities. The other labels use the preceding interpolation and averaging with their fixed placements. Pairing automatically gives the derivative value required below.

For the ordinary test write
$$
 U(H)=\sum_j\sigma_j j H_j,\qquad u_0=(n-1)L/2 .
$$
We want
$$
                 U(H)=u_0+NW,\qquad W\in\mathbb Z,\quad
                       |W|\le D/K^{2000}.                             \tag{4}
$$
We only need this equality over $R$ for now. The root and center potentials satisfy
$$
    \rho=\frac{p}{(p-1)^2}(1-\theta),\qquad \pi_c=\rho-\theta .
$$
Take $(g,t)=(\lceil.6304K\rceil,\lceil.471K\rceil)$ at three, and $(\lceil.314K\rceil,\lceil.248K\rceil)$ at five. On the ordinary hypotheses, eventually
$$
       g\ge\rho K+100A_*,\qquad t\ge\pi_c K+100A_*,
       \qquad p^g=o(n),\qquad p^t=o(D/K^{2000}).
$$
By Part G (5) with two local moments, a multiple over $R$ of $p^g$ of the first sum can be transferred between any two progressions while keeping all totals and all global moments. Indeed its tree coordinates change by zero or plus or minus this amount. Between two active center labels a multiple of $p^t$ suffices since the change is zero above the center. The powers dominate the required exponents in Part G. For opposite parity signs a transfer of the first sum by $y$ changes $U$ by $\pm2y$.

If both majority signs occur in the ordinary test, choose $W$ in $[0,p^t)$ so (4) holds modulo $p^t$, using $p\nmid N$. Correct the difference exactly between opposite majority progressions. Otherwise reserve one minority change, possible by the two active budgets. Move it by $2p^{d_i}Z$ in its label, canceling its signed moments on the majority progression by interpolation. The change to $U$ is $4p^{d_i}Z$ regardless of parity. First impose (4) modulo $p^{d_i}$ with $0\le W<p^{d_i}$. Then choose $0\le Z<p^{g-d_i}$ to reach (4) modulo $p^g$. This move is $o(n)$ and stays clear of the other chosen minority sites. Correct the last difference on two opposite mains. This proves (4).

### 3. Refining counts without losing (4)

Split every selected class into the full set of residues modulo $p^h$, using the active parity on each. Actual step is $2p^h$. Let $b_{i,j}$ be the count required on one of these progressions. They can be chosen to be ordinary integers with
$$
          b_{i,j}=(1+o(1))B_i/p^{h-d_i}                               \tag{5}
$$
while keeping all lifted data and (4). In the paired case require reflected counts. In particular at a fixed label use (5) on the even half and its reverse.

Indeed the lifted signed totals give residues over $R$. Inside $I_i$ we can move a signed total by any multiple over $R$ of
$$
              p^{\lceil\lambda_i K/(p-1)\rceil+80A_*}
$$
between two of its fine progressions while fixing the signed first sums on every fine progression and main. Apply Part G (5) with two coordinates to the refined tree. Full expansion leaves all the old potentials unchanged. Every affected coordinate has parent potential at most that of $I_i$, namely $\lambda_i/(p-1)$. This preserves $U$. With pairing, construct the transfer on the representative side first. Retain all the labels in the interpolation tree, using just the even side in a fixed label. All fine totals and first sums other than the specified changes stay fixed. Add the negative reverse of the correction, which installs just the mate changes. Here the individual signed first sums are fixed at the initial transfer, before adding its negative reverse. With $m=n-1$ that operation sends an increment $(y,J)$ to $(-y,J-my)$ on its mate. The two induced first-sum increments cancel on that parity, so $U$ is preserved. A fixed label's two sides have distinct parities. Round to the desired shares in the supplied residues on independent progressions, taking the last by subtraction within each label. Even the sum of all rounding errors within that label is negligible compared with one share by (1).

### 4. The quotient for sampling

Use the main step differences of the columns
$$
          V(j)=(j^a)_{1\le a<K},\qquad
          (V(j),\sigma_j j)\quad\text{in the ordinary case}.
$$
Use $V$ alone in the paired case. Write $\mathcal L$ for their span over $R$. This has full rank in the respective space. Indeed a polynomial of degree below $K$ with zero constant, plus a multiple of $\sigma_j j$ when present, constant on each main, must vanish by polynomial identity and the two parities. Let $\mathcal G$ consist of the quotient of the full coordinate module by $\mathcal L$ times one cyclic factor per independent fine count, of order the smallest $p$-power exceeding $n$. As usual we identify an $R$-element in a cyclic $p$-group by reducing its prime-to-$p$ denominator.

On each independent fine progression take independent bits with mean its chosen count divided by its number of available sites. These progression lengths are $(1+o(1))n/(2p^h)$. Each realized bit contributes the column multiplied by the parity sign of the change, adding the literal negative reverse contribution at the mate in the paired test. It also contributes its independent count indicator. The target in the quotient is $V(A)/2$, by linear extension, with (4) appended in the ordinary case, after removing all fixed sites and the main totals at representative sites. The count targets are (5). The lift matches all targets over $R$. For pairing use the independent coordinates and their specified mates. The quotient uses all main differences, without first imposing pairing. We can antisymmetrize a main correction at the end since $2$ is a unit.

Here are denominator bounds. A quotient character has polynomial
$P(X)=\sum_{1\le a<K}P_a X^a$ and in the ordinary case last coefficient $z$, with only powers of $p$ as denominators. We put $z=0$ for pairing. The condition on mains says $P(x)+z\sigma_x x$ takes integral differences on each. The finite identity for differentiation
$$
     \partial=\frac1b\sum_{j=1}^{K-1}\frac{(-1)^{j-1}}j\Delta_b^j,
           \qquad \Delta_b Q(X)=Q(X+b)-Q(X)
                                                                         \tag{6}
$$
on polynomials of degree below $K$ shows that $P'+z\sigma_x$ and $P''$ cost $O(\ell)$ there. Here cost $e$ means valuation at least $-e$. Use (6) on each fixed parity with $b=2p$ and its square for the second derivative. Values on all integers of a progression suffice, or extend from $K+2$ points by differences. The bound at one parity holds throughout its $p$-adic class on that polynomial.

By Part G (7) and Lagrange interpolation, a polynomial of degree below $K$ on the union of the mains with value cost $e$ has coefficients of cost at most $e+\rho_0K+O(\ell)$, where $\rho_0=p/(p-1)^2$ is the root resistance of this smaller tree. Apply this to $P''$ and divide by $j(j-1)$ for the nonlinear coefficients. The first-derivative tests on the two signs now give the same bound up to $O(\ell)$ on $P_1,z$. Thus all costs are at most $.751K$ eventually. This also bounds the exponent of the quotient by $p^{\lceil .751K\rceil}$ by finite group duality. In particular
$$
             A_0=1+\lceil\log_2|\mathcal G|\rceil \le p^{5A_*} .
$$

### 5. Low phases have the whole period available

The phase of a bit on a fine progression over label $i$, apart from its count constant, is
$$
       \tau_iP(x)+zx\quad\text{or}\quad
       \tau_i\big(P(x)-P(n-1-x)\big)                                   \tag{7}
$$
in the two cases, taking the positive sign for a fixed label's independent parity. Use centered real representatives $u_x$ including the count constants. For the bit means $a_x$ keep characters with
$$
                    \sum a_x(1-a_x)u_x^2\le A_0.                       \tag{8}
$$
Before normalization all discarded terms together have absolute value at most $|\mathcal G|\exp(-8A_0)<1/2$ by the Bernoulli bound.

On each fine progression the mean square of $u$ is at most $2A_0/b_{i,j}$ since the probabilities are $o(1)$. For the sup norm take a polynomial of degree at most $K^4$ with coefficients $0,\pm1$, unit ends and order at least $K$ at one. Two different subsets with the same first $K$ moment sums exist since the log number of lists is $O(K^2\log K)$. Subtract and trim. Apply this identity to (7) plus the constant at every fitting stride from each point in the longer direction. The initial centered value is bounded by the sum of the others in absolute value by distance to the integers. Squaring and averaging loses at most $O(K^{12})$ against the mean square, by counting at most $K^4$ representations of each site and using at least a constant times the length divided by $K^4$ strides. By (1) and (5),
$$
                              \max|u_x|=o(1/A_0).                     \tag{9}
$$

Put $d=\lceil K/10000\rceil$, $b=2p^d$. At step $b$ the 10000th differences of (7) are integers by the initial denominator estimate, and hence those of $u$ are zero by (9). On each such subprogression the centered values are a polynomial sequence of degree below 10000. If its degree $j$ is at least two, its nonzero leading difference has absolute value at least $p^{-.751K}$ since the constant drops out. A stride of $p^{(\log_p2-.0001)K-o(K)}$ in that subprogression fits $j$ steps and multiplies the difference by the $j$th power of the stride. This contradicts boundedness even at five, where $2(\log_5 2-.0001)>.751$.

Write $P_*=P$ for the ordinary case and $P_*=P(X)-P(n-1-X)$ for pairing. Thus $\Delta_b^2P_*$ is integral at $p$ on each supporting subprogression, and everywhere on its extension by finite differences. For a paired label this also holds on its reversed progression by shifting back two steps. The linear part in (7) has disappeared. Now the square of (6) shows that $P_*''$ costs at most $2d+O(\ell)$ on every selected label. It has the same bound on the mains by the original tests and, for pairing, their reversal. Interpolate again by Part G (7), this time on the **whole selected tree**. As above, for the linear terms use the main tests. For paired $P_*$ use that reversed main differences of $P$ are also integral. Every nonconstant coefficient of (7) has cost at most
$$
                       \rho K+2d+O(\ell).
$$
At three this is at most $.6303K$ eventually since $\rho\le.63$. At five it is at most $.313K$, even with no lower bound on $\theta$. In both cases the ceiling $b_*$ of the cost bound has $p^{b_*}=o(n)$.

The polynomial phase in (7) therefore repeats modulo one with period $p^{b_*}$ in the site, before its count constant. Within a fine progression it suffices to traverse $p^{\max(b_*-h,0)}$ sites. So (9) holds on its whole infinite extension, including the same count constant. This is the role of the spread hypothesis at three.

### 6. Descending the period

In the local integer index of the whole active parity progression over $I_i$ write the polynomial part of (7) as $Q$. Let $r$ be the least nonnegative integer for which $\Delta_{p^r}Q$ takes integer values on $\mathbb Z$. Suppose $r>h-d_i\ge5\ell$. Equation (6) at step $p^r$ gives $Q'$ of cost at most $r+\ell$ everywhere on the integers. Applying (6) at step one repeatedly gives cost at most $r+j\ell$ for $Q^{(j)}$. For $j\ge2$,
$$
            j(r-1)-r-j\ell-\nu_p(j!)\ \ge\ 0 .
$$
Thus on every progression of step $p^{r-1}$ the phase is affine modulo one, by Taylor expansion. The coefficients have only $p$-power denominators, and the count constant on such a progression is fixed. A nonintegral slope would traverse a translate of a nontrivial cyclic subgroup, impossible under (9) on its entire extension. This contradicts minimality. It follows that (7) is constant modulo one on each fine progression.

### 7. Sampling, completion and count

Consequently the weighted phase of the means agrees modulo one with the target for every retained character. Indeed the **same** fine counts occur in the lift and in the means. Reduce lift coefficients modulo a large power of $p$ to see the assertion in the finite group, using the constant phase on each independent progression. The quotient ignores the remaining main differences. The real centered arguments may be used for the means since the representative is also constant on each progression by (9).

After subtracting this phase the summand has positive real part for every retained character. To see it, for a single factor subtract the mean in its argument. Its real part is at least $1-2\pi^2 a_x(1-a_x)u_x^2$ and the imaginary part has absolute value at most $(2\pi)^3a_x(1-a_x)|u_x|^3/6$ by the cubic remainder. The sum of the argument bounds tends to zero by (8)–(9). The trivial term contributes one. The discarded estimate thus gives probability at least $1/(2|\mathcal G|)$ of matching the target. Each fine count is then exact by its modulus.

Each outcome counted has a main correction over $R$, with (4) in the ordinary case. For pairing take the negative-reverse average. Apply Part F §§4–5 to pass to an integer lift. Specifically, away from $p$ the parity totals agree with the reference $J$ in Part F (4) and in the ordinary version the prescribed $U$ differs from $U(J)$ by a multiple of $N$. The integer lift argument there for this augmented coordinate applies to the actual off-main sites. The paired version uses the paired columns and does not divide by two at the other primes. Now $|NW|\le nD/K^{2000}$, within Part F (9). The realization in Part F §4 keeps the actual center sites, gives the requested reflection in the paired case and can exclude both reflections in the ordinary case. It keeps both main counts and uses no other noncentral changes. This proves sufficiency.

For (3) let $a$ be the number of active changes counted independently, including just the even side in a fixed class. The probability of any successful outcome is at most $(K^{O(1)} C/n)^a$ from its occupied bits. Before sampling there were at least $(n/(K^{O(1)}C))^{C/f-a-1}$ distinct choices for the independent minority sites by the binomial bound in the reserved intervals, allowing the loss of one site. Without a marked change one may omit the subtraction of one. These choices give distinct centers since the two parities on each nonfixed label have fixed roles and the reserved site stays in a separate interval. The group loss and a possible factor $n$ are absorbed by $O(C\log K)$ since $A_0\le p^{5A_*}$ and $C\ge p^{1000A_*}$. The upper bound follows by choosing $C$ sites, or $C/2$ reversal pairs. This proves (3).

## Part J. A digit test and the full test at five

### 1. Statement

Let $v=\nu_2(n)$, $T=2^v$, $K=T-1$, $N=2^K$. We use the critical range
$$
      N\le n<2N,\qquad 15\nmid n,\qquad v\text{ sufficiently large}.
$$
Take $p=3$ if $3\nmid n$, otherwise $p=5$. Put $\ell=\lceil\log_p(2K)\rceil$. Choose any
$$
 q=p^b,\quad b\ge2,\qquad K/q\ge10^5\ell,\qquad
           q/p\le n\bmod 2q\le 2q-q/p .                             \tag{1}
$$
Remainders are least nonnegative. Put
$$
           H=\lceil4K/q\rceil,\qquad Q=p^H.
$$
Write $A_r^Q=\sum_{0\le i<n,\ i\equiv r\bmod Q}(-1)^i$. Compute
$$
 C_Q(n)=\min_S \sum_{r\bmod Q}|S_r-A_r^Q|                            \tag{2}
$$
over integers $S_r$ satisfying
$$
     S(X)\equiv (1-X)^K G(X)\bmod (X^Q-1),\qquad G\in\mathbb Z[X],
                 \qquad S_r\equiv A_r^Q\bmod2 .
$$
For prescribed reflection require $S_r=-S_{n-1-r}$ as well. In both other tests omit reflection on the lists. No primary totals, orientation choices, individual size bounds or further inequalities need be supplied.

**Theorem 1.** With (1), a Littlewood polynomial of length $n$ and order at least $K$ at one exists if and only if
$$
                            C_Q(n)\le n-N .                         \tag{3}
$$
This holds with the respective tests for ordinary existence, prescribed negative reflection and exclusion of both reflections. Order at least $K$ is automatically exact. The bit cost is $2^{O((K/q)^2)}$. At a passing length the theorem does not assert that a specified $S$ can be attained.

**Theorem 2.** At five the criterion holds even without (1) if $Q=5^{\lceil .32K\rceil}$. The cost bound then is $2^{O(K^2)}$. This is a deduction from Part F. The digit version gives smaller sufficient sizes.

For necessity write $A=\sum_{0\le i<n}(-1)^i X^i$, and orient the sign polynomial $F$ by $F(-1)=N$. Indeed the reduction modulo two has exact order $K$ at one, so the integral quotient by $(1-X)^K$ is odd at $-1$. Thus $F(-1)$ is an odd multiple of $N$ and $|F(-1)|<2N$. Put $F=A-2J$. Exactly $L=(n-N)/2$ changes occur, each contributing $(-1)^i$ to $J$ at its site $i$. Projecting to $Q$ proves (3). The minimization uses Part H Theorem 1, rotating any reflection center to zero. For the larger depths here keep $H$ explicit in Part G (4), substituting $D=H$ in that formula. Estimates (5)–(6) there use $B=40(H+\ell+2)$ for one local moment. The proof uses the depth only through that bound and the number of vertices. The same interpolation and state count therefore cost $p^{O((H+\ell)^2)}$ times a polynomial in $K$ and $p^H$. The cost envelopes of Part H have at most polynomially many centers in that tree size. Indeed the rounding error at a node is bounded by the incoming step times the number of vertices below it including the node itself. For the paired version the same estimate applies on the independent side. The factors polynomial in $K$ cover the bit sizes of the individual targets and the input length in bits for $n$. This gives both time statements, also when the number of classes is large compared to the binary input.

### 2. The core of a passing list

Use a passing list and project it by summing to coarser cycles. We may work through the cutoff in Part F §1 since higher lengths already give all relevant successes. Write
$$
 D=p^{T/(p-1)-1},\qquad
 n\le N+wD+p^{\gamma K},\qquad
 \gamma=.18\ (p=3),\quad .06\ (p=5)
$$
with weight $w$ as in Part I. The projected list at $p$ satisfies the conditions in Part C §2, including norm at most $n-N+p$. Thus it is one of the oriented rows there, scaled by $D$. This step uses only the cyclic congruence, parity and norm, as in Part C (6)–(8). At unrestricted weight eight, including exclusion of reflections, $n\ge N+8D$ follows since $n,N,8D$ are multiples of eight and the possible loss is at most five. Use the exact comparison in Part F. For prescribed reflection the zero-free row is excluded by reflection. Henceforth all primary data are rows of Part I.

Set $Z_r=(A_r^Q-S_r)/2$, with $\sum|Z_r|\le L$. All projected signed totals are written $Z_u$ for their class $u$, and likewise $S_u$. The center has label $c=(n-1)/2\bmod p$ and $Z_c=0$. On all other primary labels take just the mains with totals $z_a=Z_a$. The residual center budget is $M=(L-\sum_{a\ne c}|z_a|)/2$ per parity as in Part I. This is integral since $L$ is even and the signed totals sum to zero. We have
$$
              \sum_{r\equiv c\bmod p}|Z_r|\le2M,\qquad
                        0\le M\le p^{\gamma K}.
$$

Over $R=\mathbb Z_{(p)}$ there is already a lift $J$ with these totals on all $Q$-classes, matching the moments of $A/2$ below degree $K$. Use $(A-(1-X)^K G)/2$. An integer representative in (2) exists by definition. Later we move the lift into the actual interval.

### 3. Where the active classes are

For Theorem 1, group the center classes first at depth $b-1$. Use the following rule.
* If $S_u\ne0$ on a parent, take that entire parent as active.
* Otherwise take as active its children at depth $b$ with $S\ne0$. Leave the other children for literal placements.

Every parent in the second case has even size. Its size is either floor or ceiling of $n/(q/p)$. By (1) it is between 1 and $2p-1$ modulo $2p$. In fact $n/(q/p)$ belongs to a translate of $[1,2p-1]$ by a multiple of $2p$, and rounding preserves this. If an even number of consecutive places on that progression are distributed over its $p$ children, all child sizes can be even only for a multiple of $2p$. Thus there are at least two odd-size children, giving at least two nonzero sums. The same rule is invariant under reversal for a paired list.

For the current calculation of Part I, temporarily refine full parents and the mains completely through depth $b$. There are at least two retained children of every depth-$b-1$ vertex. The potentials and incoming weights satisfy
$$
       a_u\le \frac{p}{2p^j}\quad (\operatorname{depth}u=j),\qquad
       \pi_y\le\frac{p^2}{2(p-1)q}\quad(\operatorname{depth}y=b-1).
                                                                        \tag{4}
$$
To prove them, direct unit current into the root, with unit edge resistances and resistance $1/(p-1)$ from each terminal to ground. The currents and potentials are exactly those of Part G §2. Eliminating the terminal vertices gives a shunt of conductance $(p-1)/p$ per retained child at its parent. Reducing the number of children to two everywhere can only increase the potential at every parent. Indeed the new potential minus the old satisfies the new network equations with nonnegative sources at the parents, equal to lost conductance times old potential. A negative minimum would propagate to a vertex with a positive shunt, impossible. With two children everywhere each parent carries $p/q$ by symmetry, so its potential is $p^2/(2(p-1)q)$. This proves the second bound. Each actual terminal current is at most $p/(2q)$, giving the first by summation.

The center resistance is at most $p/(2(p-1))$ since this holds at depth $b-1$ and the earlier splits are full. Its incoming weight is therefore at least
$$
      \left(1+\frac{(p-1)^2}p\left(1+\frac{p}{2(p-1)}\right)\right)^{-1},
$$
namely $3/10$ or $5/31$. Thus Part I has ample spread. At each active class of depth $j$, the cyclic divisibility gives $p^{\lfloor K/p^j\rfloor}\mid S_u$ by reducing $(1-X)^{p^j}$ modulo $p$ on that cycle. Hence
$$
        |Z_u|\ge (p^{\lfloor K/p^j\rfloor}-1)/2
                 \ \ge\ p^{\lceil a_uK/(p-1)\rceil+1000(b+6\ell+2)}    \tag{5}
$$
for large $K$, since $p/(2(p-1))\le3/4$, $b\le\ell$ and $K/p^j\ge10^5\ell$. Each inactive child has $Z_u=0$ since its alternating sum is even and of magnitude at most one. Thus the active nets sum to zero and include both signs.

### 4. Substitution on the missing classes

Put $V(x)=(x^i)_{1\le i<K}$. Use the mains, and choose one parity on each active class. Let $\mathcal L$ be the $R$-module generated by differences of $V$ along each available progression of that parity in the actual interval. It has full rank by polynomial identity on just one main. For $x,x'$ in any one inactive child,
$$
      x\equiv x'\pmod Q\quad\Longrightarrow\quad
                      V(x)-V(x')\in\mathcal L .                      \tag{6}
$$
Neither integer in (6) has to be in the actual interval.

To see this take a dual polynomial $P\in\mathbb Q[X]$ of degree below $K$, thus one with integral differences over $R$ on each of the progressions. A progression has step $s=2p^d$ with $d\le b$, and length far greater than $K$. Write $\Delta_s P(X)=P(X+s)-P(X)$. Newton interpolation extends integrality of $\Delta_s P$ to the entire class modulo $p^d$, including both parities, because the required Newton arguments are integral at $p$. On that class the derivative has cost at most $b+\ell$, by
$$
          sP'=\sum_{i=1}^{K-1}\frac{(-1)^{i+1}}i\Delta_s^i P .
$$
This finite operator identity follows by composing the formal logarithm and exponential on polynomials of degree below $K$.

Let $y$ be the parent of the missing child and $w$ any representative of $y$. Apply Part G (9) to $P'$ on the retained tree. The bound at $w+p^{b-1}Y$ is a coefficient cost at most
$$
             b+\ell+K\pi_y+5(b+\ell+2) .
$$
Indeed the $K$ interpolation nodes are on available classes. Each Lagrange denominator costs at most $K\rho+3(b+\ell+2)$ and on substitution each numerator gains at least $K(\rho-\pi_y)-2(b-1)$ by counting nodes on the path to $y$, omitting one node. Integrating in $Y$ loses at most $\ell$ more for all nonconstant coefficients of $P(w+p^{b-1}Y)$, even ignoring the factor $p^{b-1}$. These costs combined are less than $H-(b-1)$ by (1), (4) and $p^2/(2(p-1))\le25/8$. Thus $P(x)-P(x')\in R$ since the arguments in $Y$ agree modulo $p^{H-b+1}$. Duality over the discrete valuation ring $R$ gives (6).

### 5. Spending the budget

For each $Q$-class $r$ in an inactive child take $|Z_r|$ literal changes there of parity sign $\operatorname{sign}Z_r$. At active classes use $|Z_u|$ changes of the indicated sign, specified just by count. For paired data reflect all choices on representatives to their mates. The unique fixed $Q$-class has net zero. It belongs to an inactive child in this case, since the containing parent and child are fixed and have zero $S$.

The total used over the center is even since the signed totals add to zero. It is at most $2M$ by projection and the triangle inequality. In the ordinary test spend the remainder in balanced pairs on one active class. In the paired test spend it literally on reversal pairs in the fixed $Q$-class. There is room for all literal placements since each parity at each label has at least $\lfloor n/(2Q)\rfloor$ slots, and
$$
             4/9+.18<\log_3 2,\qquad 4/25+.06<\log_5 2.
$$
This supplies both budgets exactly, with (5) for every active class.

In the lift of §2 replace the coefficients on each inactive $Q$-class by its literal changes. The signed total on that class is unchanged. The entire moment error belongs to $\mathcal L$ by (6), by subtracting a representative column from every column in the class. Correct the error using the available progressions, without changing any main or active total. Moving all coefficients on those classes to the actual progressions likewise preserves all these data by Newton interpolation. This is precisely Part I (2). No derivative value is required at this step. The hypotheses for Part I Theorem 1 now hold, proving the sufficiency in Theorem 1. In particular we need neither sign capacity on every class of a general minimizing list nor a prescribed fine distribution of the eventual words.

### 6. Five with no digit hypothesis

For Theorem 2 leave no active classes in the center. Use the same argument for (6) on the mains alone, with the root instead of $y$. The root resistance is $p/(p-1)^2=5/16$. The cost of the nonconstant coefficients on the whole line is at most $(5/16)K+O(\ell)$, strictly below $.32K$ eventually. Thus (6) holds on all center classes with $Q=5^{\lceil .32K\rceil}$. Spend $|Z_r|$ literally over the center, then all leftover pairs in its fixed $Q$-class. Without pairing, choose unused sites of both parities there, even if the net there is nonzero. The capacity follows from $.32+.06<\log_5 2$. With pairing use the same reversal choices as before.

The main corrections give Part F (5) with $b=M$ in that notation. The binomial and power columns test the same module membership after the common invertible rational change of coordinates. Apply Part F Theorem 1 at five. This proves Theorem 2, including equality.

## Part K. The first nonzero central projection

### 1. The setting at three

The rest of the unrestricted-depth argument is at $p=3$. The symbol $L$ will soon refer to a quotient of $K$. Write out the number of changes as $(n-N)/2$ when using that convention. In this part take
$$
 K=2^v-1,\qquad v=\nu_2(n),\qquad N=2^K,\qquad N\le n<2N,
 \qquad 3\nmid n,\qquad D=3^{(K-1)/2}.
 \tag{1}
$$
Assume $v$ sufficiently large. At an odd cycle rotate so that the fixed point of $i\leftrightarrow n-1-i$ becomes zero. This uses the inverse of two on the cycle and is consistent under projection. Use $\mu$ for the even number of sites in the class of zero at size three. Here we study the case
$$
 3^{1+\nu_3(\mu)}\lceil\log_3(2K)\rceil^5>K .
 \tag{2}
$$
For every power $M$ of three dividing $\mu$, each center class on the $3M$-cycle contains an even number of sites, with alternating sum zero. Indeed the center sites occur every three positions.

Set
$$
 \begin{gathered}
 K=3\ell+s,\quad 0\le s\le1,\quad t=2-s,\quad d=t+\nu_3\binom{\ell}{t},\\
 m_0=3^d,\qquad m=3m_0,\qquad W=3^{K/(2m)}.
 \end{gathered}
 \tag{3}
$$
We have $9\le m\le27v$. For odd $v$ we have $\nu_3(\ell)=\nu_3(v-1)$ by factoring $2^{v-1}-1$. For even $v$ only one of $\ell,\ell-1$ can contribute, and their valuations are $\nu_3(v)$ and $\nu_3(v-2)$ respectively. This uses $\nu_3(4^a-1)=1+\nu_3(a)$ by cubing and taking powers prime to three. In particular every ternary power of size $K^{o(1)}$ divides $\mu$ under (2) for large $v$.

### 2. Two consequences of a central projection

Put $x=1-X$, $U_j=1+\cdots+X^{j-1}$. Prescribe the primary row $Df$ with $f=(0,1,-1)$ or its negative. On an $X$-cycle of size $3M$ the entries at the multiples of three form the center, with $Y$-period $M$ for $Y=X^3$. For a polynomial use the notation
$$
 u=1-Y,\qquad [H]=H_0(Y)\quad\text{if}\quad H=\sum_{i=0}^2 X^iH_i(Y).
 \tag{4}
$$
The center is the reduction modulo $Y^M-1$ of $A=[x^KG]$. Here $A$ denotes a projection of the sign polynomial or of its algebraic representative. We reserve the phrase alternating word for the reference signs. The primary prescription forces $A(1)=0$.

**Lemma 1.** There is an admissible profile of absolute sum $2D$ at $M=m_0$, even with negative reversal. Thus
$$
 n>N+2D+K^2W
 \tag{5}
$$
suffices for all three sign conclusions. In that case there is also a cycle with the strict margin of Part A at its largest ternary power.

**Lemma 2.** Suppose $G$ is integral at three and the center vanishes modulo $Y^{m_0}-1$. Put $g=\ell-t-1$. Then
$$
 A=(1-Y^{m_0})B,\qquad B(1-u)=u^g\left(E(u)+\sum_{b=1}^g e_{-b}u^{-b}\right),
 \quad \nu_3(e_{-b})\ge b/2 ,
 \tag{6}
$$
where $E$ has coefficients integral at three and a unit constant term. At the next level the center is therefore nonzero. We will need the following converse. At $M=m$ any integral center with the same lower zeros and the prescribed leading residue of §6 is attainable over $\mathbb Z_{(3)}$. The other primary labels can be completed integrally, respecting parity and, for an antisymmetric prescription, negative reversal. We prove the lemmas in §§3–7.

### 3. Local and integral prescriptions

At cycle size $z$ the map $x$ on integral cycles has image all sum-zero cycles. On the latter its determinant in absolute value is $z$, by multiplying over nonidentity roots. Thus among sum-zero cycles the index of the multiples of $x^K$ is $z^{K-1}$. At $z$ a power of $p$ we can test the divisibility locally at $p$, meaning that denominators prime to $p$ are allowed. We use this also for a partial prescription with an unconstrained set of other entries. Given a local solution and an integral completion ignoring divisibility, multiply the first by a common denominator and the second by the index. The two scalars are coprime. An integral combination with resulting scalar one gives an integral solution, provided the completion has sum zero. We prescribe the exact base totals and all central entries this way. Parities and reflection on the remaining labels are installed separately.

At a primitive cube root $\xi$ put $\pi=1-\xi$. Every sum-zero primary row is identified by its value in $\pi\mathbb Z[\xi]$. Indeed the polynomials of sum zero are the multiples of $x$ and evaluation determines them on the cycle. Divisibility by $x^K$ is equivalent to membership of the value in $\pi^K\mathbb Z[\xi]$ by lifting the quotient. We have $\pi^2=-3\xi$ so $Df$ is allowed. At higher periods we use the same local setup with $p=3$, working over $\mathbb Z_{(p)}$.

### 4. A first coefficient independent of the quotient

Write
$$
 R=(x^p-u)/p,\qquad
 B_j(Y)=[R^j x^s G].
$$
The polynomial $R$ has integer coefficients. The center before reduction is
$$
 A=\sum_{j=0}^\ell p^j\binom{\ell}{j}u^{\ell-j} B_j(Y).
\tag{7}
$$
The prescribed value of $G(\xi)$ is $D f(\xi)/\pi^K$. Thus differences of quotients are multiples of $U_p(X)$ before reduction. In particular $B_j(1)$ is independent of the quotient whenever $s+j>0$, since $x$ and $R$ vanish at one. If $s>0$ the product $x^s U_p(X)$ vanishes on the base cycle, and similarly for $R U_p(X)$. We require
$$
 B_0(1)=0\quad(t=1),\qquad B_1(1)=0\quad(t=2),
 \qquad B_t(1)\not\equiv0\bmod p .
\tag{8}
$$
For the zero statements, the residues of $G$ at size $p$ have the symmetry $G(X^{-1})=X^K G(X)$ there. Indeed this holds at $\xi$ by negative reversal of $f$ and odd $K$, and at one as well. If $s$ is odd then $x^sG$ is antisymmetric on the cycle. If $s=0$ then $RG$ is antisymmetric since $R(X^{-1})=-R(X)$ on that cycle. Either has zero entry at the origin.

For the last statement of (8) use $K=K_0+6L'$ with $K_0=3$ or $7$. For $f=(0,1,-1)$ the two base values of $B_t(1)$ modulo three are respectively $2,1$. Negate for the other orientation and multiply by $(-1)^{L'}$ to advance. To check the base values, start with $3^{\lfloor K_0/2\rfloor} f$ and take $K_0$ successive partial sums on the cycle, subtracting the mean after each except the last. This gives a quotient $G$. Then multiply by $(X^2-X)^t x^s$ and take label zero. For the rule of advance note that $p/\pi^{p-1}$ is the product of the other geometric factors and reduces to $(p-1)!\equiv-1\bmod\pi$. Its $p$-th power is $-1$ modulo $p$. This is precisely the multiplier on the quotient value at $\xi$ for one advance. A multiple of $U_p(X)$ makes no difference to the tested entry, and neither does a multiple of $p$ modulo $p$.

### 5. All possible centers below the obstruction

Let $M=p^b$ with $1\le b\le d$. Work in
$$
 \mathcal R=\mathbb Z_{(p)}[Y]/U_M(Y),\qquad h=\lfloor(K-1)/p\rfloor ,
$$
where the coefficient ring is the rationals integral at $p$. Multiplication by $u$ is injective here, with inverse available over the rationals. A center of sum zero is determined by its class modulo $U_M$ since its value at one is also fixed. We claim the possible classes of $A$ are exactly
$$
 u^{h+1}\mathcal R .
\tag{9}
$$

For a Laurent monomial $c/u^i$, $i>0$ and $c$ integral at $p$, it is sufficient for membership in $\mathcal R$ that
$$
 \nu_p(c)\ge b+\lfloor(i-1)/(p-1)\rfloor .
\tag{10}
$$
Indeed expand $M/U_M$ as a power series in $u$. Its coefficient of degree $z$ has valuation at least $-\lfloor z/(p-1)\rfloor$. Each factor in $U_M$ is a cyclotomic polynomial at a positive power of $p$, with constant term $p$ in $u$ and all coefficients below the top degree divisible by $p$. Expand the reciprocal after dividing by $p$. Each denominator factor requires at least $p-1$ degrees. Now subtract from $c/u^i$ the product of $U_M$ with the negative-power part of $c/(u^i U_M)$.

We apply (10) to (7) after division by $u^{h+1}$. Put $\delta=h+1-\ell$, zero if $s=0$ and one otherwise. The pole orders before using $B_j$ are $j+\delta$. The terms with $j<t$ give integral polynomials by (8), including the possible constant at $j=s=0$. For $j\ge t$ use
$$
 \nu_p\left(p^j\binom{\ell}{j}\right)
 \ge d+j-t-\nu_p\binom jt .
\tag{11}
$$
For $j=t$ the pole has order two, which is within (10). Here $t>0$ because $d\ge1$. For $j>t$ use
$$
 j-t-\nu_p\binom jt\ge\lfloor(j+\delta-1)/(p-1)\rfloor
\tag{12}
$$
except at $p=3,t=2,j=3$. For that term $B_3$ belongs to the ideal $(3,u)$ since $R^3\equiv Y^2-Y\bmod3$. Either gain covers the missing unit of valuation. For (12) one can substitute through $j=11$. From then on $\nu_p\binom jt\le\log_3 j$ since $t\le2$, and $j/2-2>\log_3 j$ for $j\ge12$. This proves inclusion in (9).

Changing $G$ by $U_p(X)J(Y)$ gives an increment $u[x^{K-1}]J$ in $A$. By the inclusion just proved,
$$
 Q=[x^{K-1}]/u^h\in\mathcal R .
$$
It is a unit. In fact evaluate at $Y=\xi$ and reduce modulo $\pi$. Expand $x^{K-1}=x^{K-1-ph}(u+pR)^h$ and take the indicated component. The term without $pR$ gives one after division by $u^h$, and $p/u$ vanishes modulo $\pi$ there. The reduction of $\mathcal R$ modulo $p$ is the truncated polynomial ring in $u$ through degree $M-2$, so an element with constant term one modulo $p$ is invertible there. The multiplication determinant is a unit at $p$, giving invertibility in $\mathcal R$. This proves (9), including existence of the zero center. At $M=1$ the base itself gives the zero.

### 6. The forced digit

For the moment put $m_0=p^d$ and $m=p m_0$, regardless of parity. Take a center $A$ zero modulo $Y^{m_0}-1$, possible by §5. Put
$$
 g=\ell-t-1,\qquad
 B=\frac{A}{1-Y^{m_0}},\qquad
 \rho=\frac{p^t}{p^d}\binom{\ell}{t} B_t(1)\bmod p .
\tag{13}
$$
In particular $\rho$ is nonzero. Use a primitive $m$-th root $\eta$ and also write $u$ for $1-\eta$ at evaluation. In the ring $\mathbb Z_{(p)}[\eta]$ this is a uniformizer, meaning every nonzero element is a power of $u$ times a unit. To see it, $p$ is associated to $u^{\phi(m)}$ by multiplying over unit exponents as in Part A §2, and a polynomial in $u$ with constant coefficient prime to $p$ is a unit by the same determinant argument as in §5. In the power basis up to degree $\phi(m)-1$ the valuations of the nonzero terms are all different, giving the assertion. We claim
$$
 B(\eta)\equiv \rho u^g\pmod{u^{g+1}} .
\tag{14}
$$

To prove this examine the series for
$$
 \frac{A}{U_{m_0}}=uB
  = \sum_{j=0}^\ell p^{j-d}\binom\ell j u^{\ell-j}
            B_j(Y)\frac{m_0}{U_{m_0}} .
\tag{15}
$$
The left is an integral polynomial locally. At degree $\ell-t$ in $u$ the term $j=t$ gives precisely the residue $\rho$. For $j>t$, $z=j-t$, the excess valuation at this degree is at least
$$
 z-\nu_p\binom jt-\lfloor z/(p-1)\rfloor .
\tag{16}
$$
For $t=1,2$ this is positive except at $p=3$, $(t,j)=(1,3),(2,3),(2,4)$, where it is zero. In those cases use $B_j\in(3,u)$, which saves a denominator at $z=2$ even when only the factor $u$ is present. For $z=1$ one more check is needed.

In the case $p=3,t=2,j=3$ we have $s=0$, $m_0\ge9$. The constant $[G] (1)$ vanishes modulo three. Indeed evaluate $A$ at a primitive cube root of $Y$ and divide (7) by $u^\ell$. Since $A$ vanishes there and $3/u$ vanishes modulo the uniformizer, $[G] (1)\equiv0\bmod3$. Thus $B_3\equiv(Y^2-Y)[G]\bmod3$ belongs to $(3,u^2)$. This gives the strict gain also in this case.

At degree $\ell-t-i$, $i>0$, only terms $z\ge i$ can contribute. Their valuations are at least
$$
 z-\nu_p\binom jt-\lfloor (z-i)/(p-1)\rfloor
 \ \ge\ i/(p-1),
\tag{17}
$$
with the same extra factor of three needed at $(p,t,j)=(3,2,3)$ when $i=1$. Indeed $z-\nu_p\binom jt\ge\lceil z/(p-1)\rceil$ except there. These numerical bounds follow by substitution through $j=11$ and the estimate after (12).

Thus after evaluation at $\eta$ the lower-degree terms all have $u$-valuation strictly greater than $\ell-t$, since $\phi(m)=(p-1)m_0$. The upper-degree terms do too by integrality. This proves (14). It also rules out continuing the zero center to this level or beyond.

Conversely every value in (14) can be realized. Start with one choice as above. All such values are its products by $1+uJ(\eta)$ for $J$ integral at $p$, since $B(\eta)$ has valuation exactly $g$. Multiply the full cycle by $1+uJ(Y)$. This preserves the base prescription and the lower zeros. The new value determines the center uniquely, since the center is zero on $Y^{m_0}=1$ and the other roots are all primitive at size $m$. Use §3 to obtain integral cycles for any integral prescription satisfying the test. This multiplication avoids any need to lift the digits beyond (14) one at a time.

### 7. Completion and size

We give details about the other classes and the uniformity of the bounds. Fix the base at $p$ and a size $z=pM$ as in §3. Given a center consistent with the primary prescription and local divisibility, first obtain integral entries on the noncentral classes with the cyclic divisibility and correct base totals. This was the integral completion in §3, using for its preliminary sum-zero vector the specified center and concentrating each of the other base totals on a single entry.

For two positions over one primary label the cyclic divisibility is preserved by transfers in steps of
$$
 J=z p^{\lceil K/(p(p-1))\rceil}.
\tag{18}
$$
In fact the evaluations of the unscaled difference are zero at orders one and $p$. At every other order occurring, $p^{\lceil K/(p(p-1))\rceil}$ suffices for integral division by $x^K$ in that cyclotomic ring. For a primitive root $\theta$ of such order, $\phi(\operatorname{ord}\theta)\ge p(p-1)$ and $p$ is associated to $(1-\theta)^{\phi(\operatorname{ord}\theta)}$. Choose zero quotient at one and at order $p$. Inverse Fourier summation over the $z$ roots has algebraic-integer numerators invariant under conjugacy, hence integer numerators. The factor $z$ clears the divisor.

To install parities without reflection, above each noncentral primary label round the first $M-1$ entries to within $J$ of their common average, with the old residue modulo $J$ and the correct parity. This is possible since $J$ is odd. The last entry is fixed by the sum and has the required parity. For reflection the noncentral primary labels are in pairs. First average the cycle with its negative reverse, leaving the prescribed center unchanged. Use these new residues modulo $J$, where two is invertible. Round on one label of each pair as before and use the exact negative reverse on the other. The result after doubling has the required divisibility by (18), so the index in §3 gives divisibility before doubling as well.



For $M=K^{o(1)}$ we have $M J=o(D/M)$. Thus each noncentral primary class can be filled entirely with entries of a single sign, preserving its original cost. This proves the integral completion and the first assertion of Lemma 1 by the zero in §5. From size $m$ in $X$ apply Part A (1b) to the largest power of three at most $4K$. The cost increase is $O(KW)$, giving the strict margin in (5) since $W$ dominates every fixed power of $K$. This proves Lemma 1.

### 8. A minimality test at every period used below

For a fixed choice of flag suppose that no short profile at the largest power of three at most $4K$ has the strict margin of Part A. Here the unrestricted short test is used also if both reflections are forbidden. This hypothesis is automatic if the required word fails to exist. It will also be useful in studying positive verification when no such certificate is available.

Suppose at a $Y$-period $M=K^{o(1)}$, a power of three, that an even integer center has an order-$K$ lift over $\mathbb Z_{(3)}$ with the prescribed primary row, is antisymmetric if required and has absolute sum at most
$$
                         n-N-2D+O(1).
 \tag{19}
$$
Then **this center minimizes absolute sum** among even integer centers with such a lift and the same flag. Indeed by Part C (7), also valid over the localization, every entry is divisible by
$$
                   3^{\lfloor(K-M)/(2M)\rfloor}.
 \tag{20}
$$
A strict saving is at least this large. Complete the other labels by §7 at cost $2D$. Part A (1b) lifts the result at an additional cost $O(K3^{K/(6M)})$. Both this cost and $K^{10000008}$ are smaller in order than the saving. This gives the excluded strict margin. Notice that comparison requires only a local lift and integer center entries. No upper bound on the number of physical sites occupied by the comparison entries is needed.

## Part L. Successive projections and path weights

### 1. Three ways of supplying the data

Use Part K (1)–(3) and suppose that the strict margin of Part A is unavailable at the largest power of three at most $4K$ for the flag in use. By Part K Lemma 1 we have $n-N-2D\le K^2 W$. Take the primary row $Df$ and put $M$ equal to the central pair budget of Part F (2). In this part $M$ always denotes that budget, while $M$ in Part K denoted a period. We have
$$
     4M=n-N-2D+O(1),\qquad 0\le M\le 3^{.056K}
$$
when the budget is valid, since $m\ge9$ in Part K. The support argument below uses the following data. Here $Y$-period means the modulus of exponents after restricting to the center and dividing by three.

* Take a polynomial over $\mathbb Z_{(3)}$ divisible by $x^K$ with primary row $Df$. Rotate by a monomial so that zero on the ternary cycles is the fixed label of reversal. Make a single such choice at the largest period to be used. The lower periods inherit it. Write $Y=X^3$ and $A(Y)$ for the component on multiples of three after dividing the indices by three.
* On every low center label $u$ take additive nonnegative integer masses $B^+(u),B^-(u)$ for the two original parities. The total on each parity is at most $M$, and the signed center entry of $A$ equals $-2(B^+(u)-B^-(u))$. Indeed the alternating sum on these labels is zero. For prescribed reflection require reversed labels to have the two masses exchanged. Low labels here are at the periods used **before** the final path extensions. After that we need only the masses and their additivity.

There are three sources of such data.

1. For a passing cycle of (III), take a divisible integral representative. Put $Z_r=(A_r^{Q_*}-S_r)/2$ on the supplied cycle $Q_*$, using $A_r^{Q_*}$ for the alternating sums as in Part J. Part J §2 gives the primary row and a budget of at most $2M$ in absolute sum on the center. Sum the positive and negative parts of $Z$ separately over the descendants of each label. Their totals agree since the signed sum vanishes. The periods fit by Part Q.
2. For equality in the ordinary test of Part F take the literal center changes and use the lift from Part F §4 before the derivative adjustment. It gives the same conclusion with the counts themselves. Shifting by a multiple of all periods makes a Laurent representative polynomial if necessary.
3. For an existing word orient at minus one and take its polynomial and actual center changes. Even if there are minority changes outside the center, the same center bounds follow from Part F §2.

For these data the sum of absolute center entries at each low period is at most $4M$. Thus Part K §8 applies at every such period. The budget bound makes every entry at $Y$-period $m_0$ zero. Indeed Part K (20) there gives a divisor $\gg W^3$, whereas $4M=O(K^2 W)$. Use Part K Lemma 2.

### 2. A forced coefficient at each level

Write $L$ for $\ell$ in Part K, and define
$$
 K=3L+s,\quad 0\le s\le1,\quad t=2-s,\quad
 g=L-t-1,\qquad g+m_0=H m_0+r,\quad 0\le r<m_0 .
$$
Use $Q=m_0$ when convenient. We have $A=(1-Y^{m_0})B$ with Part K (6). Fix a number $J$ of extra layers, first bounded and later as in Part Q.

Consequently at a primitive $3P$-th root $\eta$, for **every** $P=m_0 3^i$, $0\le i\le J$, the valuation of $A(\eta)$ in units of $1-\eta$ is exactly $g+m_0$. Indeed the valuation of three is $2P$, so the degree $g$ term alone is smallest in $B$, and $1-\eta^{m_0}$ has valuation $m_0$. The latter follows also by reduction modulo three through that degree.

### 3. The supports forced by this coefficient

At layer $i$ use $P=m_0 3^i$, $m_i=3P$ (so $m_i=m3^i$), and parent indices $0\le l<P$ for the center in the $Y$ coordinate. The ambient $X$ cycle has size $3m_i$. Use the three child sums $S_{lh}$ on $l+hP$ for $0\le h<3$. Define
$$
 H_i=\lfloor H/3^i\rfloor=2e_i+b_i,\quad b_i\in\{1,2\},
 \qquad r_i=(g+m_0)\bmod P.
$$
For each $l$, the parent sum is divisible by $3^{e_i+2}$ by Part K (20) at size $3P$, since $e_i=K/(2m_i)+O(1)$ and the exponent available is $K/(2P)+O(1)$. The constants here are uniform for bounded $J$.

Put $\xi=\eta^P$, $\pi=1-\xi$. Expand $A(\eta)=\sum_l\eta^l L_l$, $L_l=\sum_h S_{lh}\xi^h$. By the unit triangular change from powers of $\eta$ to powers of $1-\eta$ and distinct valuations modulo $P$, all $L_l$ are divisible by $\pi^{H_i}$ locally, and
$$
  \sum_l (L_l/\pi^{H_i}\bmod\pi)Y^l
                  \text{ has exact order }r_i\text{ at }1
                       \quad\text{over }\mathbb F_3 .             \tag{1}
$$
Indeed $\pi$ has valuation $P$ in units of $1-\eta$. In $\sum_l\eta^l L_l$, change the basis of powers through degree $P-1$ to powers of $1-\eta$. The new coefficients have valuations multiples of $P$ and no cancellation between the different resulting degrees is possible at the least valuation. The known value $H_iP+r_i$ gives the assertion by inverting the triangular change. To recover the integer entries, subtract one third of the parent sum from all three entries. This keeps $L_l$ fixed and makes the sum zero without changing entries modulo $3^{e_i+1}$. On zero-sum rows evaluation is an isomorphism onto the ideal $(\pi)$ locally, and three is associated to $\pi^2$. Thus the entries are divisible by $3^{e_i}$. For a nonzero coefficient in (1), at least $b_i+1$ entries are nonzero after division and reduction modulo three. For $b_i=1$ the sum-zero rule forces two. For $b_i=2$ the first binomial moment also vanishes, forcing three.


Write $T_i(Y)$ for the polynomial on the left of (1). It admits a simultaneous description which we will use for successive layers. Put $P_i=P=m_0 3^i$ at layer $i$. Use $u=1-Y$ as in Part K.

**Lemma 1.** With the **same** polynomial $\overline E$ at every level,
$$
                 T_i(1-u)\equiv u^{r_i}\overline E(u)
                                      \pmod {u^{P_i}}.               \tag{2}
$$
In particular every nonzero coefficient at $l$ in $T_i$ has at least $x_i=1+(H_i\bmod3)$ nonzero children in $T_{i+1}$.

Indeed put $P=P_i$ and specialize $u=1-\eta$. In units of $u$ the valuation of three is $2P$. For $Q=m_0,P$ the ratio $(1-\eta^Q)/u^Q$ is one modulo $u^P$ by the divisibility of intermediate binomial coefficients by three. Every negative term inside the parentheses in $B$ has valuation at least $2P\lceil b/2\rceil-b\ge P$. It follows that $A(\eta)/\pi^{H_i}$ agrees with $u^{r_i} E(u)$ modulo $u^P$. Reducing each parent coefficient modulo $\pi$ gives the left side in the same ring, identified with $\mathbb F_3[u]/u^P$ by the uniformizer and the valuation of three.

Write $a=H_i\bmod3$. By $r_{i+1}=r_i+aP_i$, expand $T_{i+1}(Y)$ in powers of $1-Y^{P_i}$ with coefficients of degree below $P_i$. The coefficients below $a$ vanish and that of degree $a$ is $T_i(Y)$, by (2) at both levels and $1-Y^{P_i}=u^{P_i}$ in the field. Thus on each indicated triple the first $a$ binomial tests vanish and the next is nonzero. This gives the claim, including $a=0$.

In particular, at one layer start with $r_i$ and take one plus each of its ternary digits, least significant first through all $\log_3 P_i$ places. There is a regular subtree of nonzero labels of $T_i$ with those successive numbers of children. To see it apply the last block calculation from the highest place down. If the high digit is $a$, the lower blocks vanish, and the block at $a$ has exact order the remainder of $r_i$. For each of its nonzero coefficients the three inputs pass the vanishing binomial tests of degrees below $a$ with degree $a$ nonzero. This requires at least $a+1$ nonzero inputs by the Vandermonde determinant. Recursing on that block gives the asserted tree from the least significant digit outward.

### 4. Branching with both parities

For the longer argument take $v$ even, $j=L\bmod3\in\{0,1\}$. In this case
$$
 \begin{gathered}
 z=\nu_3(L-j),\quad w=((L-j)/3^z)\bmod9,\quad Q=m_0=3^{z+2},\\
 m=3Q,\quad g=L-3=Q(H-1)+r_0,\quad r_0=3^z w+j-3 .
 \end{gathered}
$$
In particular $z\ge1$, $H\equiv w+j\bmod2$. The symbol $w$ in this calculation is a digit parameter. The primary cost at three remains $2D$. Part R §3 treats odd $v$ and $j=2$ using just one layer.

Let $a_1,\ldots,a_{z+2}$ be
$$
      1+j,\quad3\text{ repeated }z-1\text{ times},\quad
      1+((w-1)\bmod3),\quad 1+\lfloor(w-1)/3\rfloor .
$$
They are the ternary digits of $r_0$ plus one, in increasing order of place. Starting at the center, take a regular tree with these numbers of children whose base labels all have nonzero $T_0$ coefficient. This follows by the same block argument as in Lemma 1 in successively shorter lengths from the exact order $r_0$. Let
$$
        D_a=\prod_l a_l,\qquad
        S=\sum_{l=0}^{z+2}\frac1{\prod_{u=1}^l a_u}.
$$
By (2) we may continue **each** of the $D_a$ bases with respective branching $x_0,x_1,\ldots$. This gives $R_i=\prod_{l<i}x_l$ required parents at layer $i$ above every base.

Now associate paths to the occupied labels. In layer zero start one at each qualifying child of every selected base, with qualifying meaning absolute sum at least $3^{e_0}$. Take the parity with more changes there. Its excess is at least $3^{e_0}/2$. Both parities occur over **each** base. Indeed the parent sum is zero, every child sum is divisible by $3^{e_0}$ and some are nonzero. Opposite signs of the sums require opposite parities of changes. Through the next layer continue each existing path to a child of largest count of its designated parity. For each required parent, start a path on every qualifying **child** that has no continuation, even if a sibling already carries a path. Use the same excess rule with $e_i$ at that stage. An old continuation is kept even outside the required parents. All paths at a given stage occupy distinct labels.

Within each base there are disjoint groups of final paths, charged in round $i$ in numbers
$$
 N_i=\max\left(b_i R_i,\ (b_i+1)R_i-\sum_{h<i}N_h\right).           \tag{3}
$$
Charge any still uncharged paths on qualifying children of the required parents, up to this number. At most one old continuation enters the children of each parent, and the total of previously charged paths is the sum in (3). Thus enough are available. Each charged path started at a layer no later than its charge. A path started at $i$ supplies at least $3^{e_i}/(2\cdot3^{J-i})$ changes in its final cell. Extending it another $h$ steps along the most occupied child of that parity loses at most another factor $3^h$.

Map the labels back to the original center. A prefix in the $Y$ coordinate adds its depth to the center depth one in the original coordinates. The rotation merely permutes the children and transports the designations back to the actual parity signs.

For prescribed reflection take qualifying labels and their mates, making continuation choices in pairs. A fixed label has sum zero and cannot start a path. A nonfixed label has no fixed descendant. For a lower bound one may use just a required subfamily.

### 5. Capping the currents

Use the tree of Part G §2 with the two main labels and the selected terminal classes. Call an edge weight its current. The potential at any vertex is its incoming current times its resistance, with incoming current one at the root. The drop to a child is its edge current. In particular with center current $\theta$ the root potential is $\rho=3(1-\theta)/4$ by the two main resistances $1/2$. The center potential is $\rho-\theta$. Every terminal label initially has current two thirds of its parent's potential.

Set $\gamma_i=.999/(m3^i)$ for a path actually born at $i$. Allow extension at any terminal label by a single path, splitting no current along the extension. Continue to a most occupied child of the given parity each time. At each step extend a path whose current exceeds $\gamma_i$, using its **actual starting layer** $i$. For a reflected word do it in pairs. Recompute the weights. This terminates after $O(m_J)$ extensions per path because at extension length $l$ the current is at most $(3/4)/(l+3/2)$, by the root bound $\rho\le 3/4$. Thus every depth is $O(v)$, with $J$ bounded.

All potentials at the original parent nodes can only increase in this procedure. The cost at the root increases weakly by the recursion. At a nonroot internal node the ratio of its potential to its parent's is $r'/(1+r')$, and its subtree cost cannot decrease. Hence at the end if a terminal parent has potential $P$, the final current to a path originally starting at $i$ is at least
$$
                    \min(2P/3,\gamma_i P/(P+\gamma_i)).
$$
Indeed without extension it equals $2P/3$. Otherwise, just before the last extension the path had resistance $l+3/2<P/\gamma_i$, using the earlier potential. Adding one gives the bound. It also holds with the smaller $\gamma$ of any later layer to which the path was charged.

The numerical argument uses the scale factor $m$ on both potentials and currents. If $\theta<.16$ the scaled center potential exceeds $.47m$. It is enough to prove that the required paths admit a lower bound $.16m$ on scaled current at that potential. A larger entering current meets the threshold of Part I at three. Part Q checks the count and depth requirements when $J$ grows.

## Part M. The second ternary digit

### 1. Minimality at the first split

We work with the longer case of Part L §4. In addition to $P_i,H_i,r_i,b_i,e_i$ set $a_i=H_i\bmod3$. Use the digit $T_i$ of Part L (1). The first layer, on the $Y$-cycle of size $3Q$, has minimum absolute sum among even centers admitting the required lift, by Part K §8.

Here are the exact constraints at that layer. The parent sums vanish. For a row with entries $3^{e_0} y_k$, $0\le k<3$, require even integers $y_k$ of sum zero. Write $h=H$, $b_0=h-2e_0$. Require the signed binomial sums $\sum_k(-1)^a\binom{k}{a} y_k$ to vanish modulo three for $a<b_0$. The sum at $a=b_0$, times $(-1)^{e_0}$ modulo three, is the leading letter of the row. This follows by expanding $\sum y_k\xi^k$ in $\pi=1-\xi$, since $3=-\pi^2/\xi$ and the constant is exactly zero. The letters give $T_0$, which must have order $r_0$ and leading coefficient $\rho$ of Part K (13) in $u=1-Y$. These conditions suffice. In fact at primitive order $3Q$ we have
$$
 B(\eta)=\pi^{H-1}\sum_{l<Q}\eta^l
                  \left(\sum_k S_{lk}\xi^k/\pi^H\right).
$$
Reduction of the coefficients modulo $\pi$ preserves all digits through degree $r_0<Q$ after removing $\pi^{H-1}$, and $\pi/u^Q$ has leading coefficient one. This proves Part K (14), so its converse applies.

The digit tree has arities
$$
 1+j,\quad 3\text{ repeated }z-1\text{ times},\quad 1+((w-1)\bmod3),\quad b=1+\lfloor(w-1)/3\rfloor .
$$
Each nonzero row costs at least $4$ normalized units for odd $H$, or $8$ for even $H$, by the even zero-sum triples with a fixed nonzero letter. These costs are attained with permutations and signs of $(2,-2,0)$ and $(2,-4,2)$. The product lower bound on the support is attained by the field polynomial proportional to $(1-Y)^{r_0}$. Thus minimality forces exactly this many nonzero rows, with every other row zero as an integer triple. The digit tree exhausts the support. On each last group of three, $T_0$ is, up to cyclic permutation and multiplication by a unit, $(1,0,0)$, $(1,-1,0)$ or $(1,1,1)$ according to $b$. This uses the vanishing lower binomial moments in the last digit. Each nonzero row supplies both parity designations by its zero parent sum.

For clarity, the support bound is the polynomial weight bound of Massey, Costello and Justesen, proved here by the block argument of Part L §3. For even $H$ a nonzero row after normalization has all three entries nonzero modulo three, so the even sum-zero entries have absolute sum at least eight. For odd $H$ two nonzero even entries already cost four. The minimizing rows just given realize both nonzero letters by negation. For prescribed reversal translate $\rho(1-Y)^{r_0}$ by exponent $-r_0/2\bmod Q$. Its reversal sign is $(-1)^{r_0}=(-1)^{H-1}$ since $g$ is even. This is precisely the letter reversal law on taking the negative reverse of a row. A shift within the row acts by a power of $\xi$, which is one modulo $\pi$, and conjugation sends $\pi$ to $-\pi$ times a unit congruent to one. Take minimizing rows in pairs. A fixed nonzero row is possible only for odd $H$ and uses two opposite even entries at the exchanged children. Thus the same minimum is attained with reflection. The paired comparison will be used throughout, as detailed in Part R §2.

### 2. Two adjacent digits

Use $u=1-Y$. By Part L §2, the center polynomial is
$$
 A=(1-Y^Q)u^g\left(E(u)+\sum_{b>0} e_{-b}u^{-b}\right),\qquad \nu_3(e_{-b})\ge b/2 .
$$
Here $E$ has coefficients integral at three and unit constant. We also have $9\mid e_{-1},e_{-2}$ in the localized ring. To see this, in Part K (15) after removing $u^g$ from $B$, the summand of index $k$ is
$$
 3^{k-z-2}\binom Lk\, u^{2-k} B_k(Y) Q/U_Q(Y).
$$
Indices below 3 cannot contribute. For $k=3$, $R=X^2-X$ gives $B_3=(Y^2-Y)B_0-3Y B_1$ and $B_1(1)=0$, so the constant vanishes. For $k=4$, $B_4=(Y^2-Y)B_1-3YB_2$ has constant and linear terms divisible by three. The outer scalar already has valuation at least one, and $Q/U_Q$ has integral constant and linear coefficients. For $k\ge5$ both coefficients have valuation at least
$$
 k-2-\nu_3\binom{k}{2}-\lfloor(k-3)/2\rfloor\ge2.
$$
Check $5$ through $10$ directly, then use $\nu_3\binom{k}{2}\le\log_3 k$. The additional divisibility is important at $r_0=0$.

At one level abbreviate $P=P_i,h=H_i,a=a_i$. Let $\eta$ be primitive of order $3P$, $\xi=\eta^P$, $\pi=1-\xi$. For the three child sums $S_{lh}$ (use $k$ as child index below) take the two digits
$$
 \frac{\sum_{k=0}^2 S_{lk}\xi^k}{\pi^{H_i}}\equiv T_i[l]+\pi U_i[l]\pmod{\pi^2}.
$$
The reduction is over the field of three elements with a square-zero $\pi$. Identify vectors with polynomials of degree below $P$. Write
$$
 u^{r_i}\overline E(u)\equiv T_i(Y)+u^P Z_i(Y)\pmod{u^{2P}}.
$$
For $q=Q$ or $P$ let $\Delta_q$ be convolution modulo $Y^P-1$ with $u^{P-q}(Y^{q/3}-Y^{2q/3})$. Then
$$
 U_i=Z_i+D_i,\qquad D_i=(a\Delta_P-\Delta_Q)T_i. \tag{1}
$$

Indeed $3$ has valuation $2P$ in units of $u=1-\eta$. In $(1-\eta^q)/u^q$ only the two interior indices $q/3,2q/3$ survive modulo $u^{2P}$, with coefficients $3,-3$ modulo nine by the binomial formula. Also $3\equiv-u^{2P}$ modulo $u^{3P}$ from $\pi^2=-3\xi$ and $\pi/u^P\equiv1\bmod u^P$. Thus the ratio is
$$
 1-u^{2P-2q/3}+u^{2P-q/3}\pmod{u^{2P}}.
$$
The negative terms disappear at this precision by the preceding estimates. Apply the ratio at $Q$ once and at $P$ to power $-h$. Products of the corrections vanish. In characteristic three $u^{q/3}-u^{2q/3}=Y^{q/3}-Y^{2q/3}$, giving (1) on reduction in $\mathbb F_3[u]/u^{2P}$. Here $\pi$ reduces to $u^P$.

### 3. A finite transition

At one parent let $t=T_i[l], s=U_i[l], d=D_i[l]$. Let $(x,y,z')$ be its next three leading digits and $s'$ the sum of its three next second digits. The list
$$
 (x+y+z',\,z'-y,\,z',\,s')
$$
begins with $a$ zeros followed by $t,s-d$. Indeed expand $T_{i+1}+u^{3P}Z_{i+1}$ in blocks of $u^P=1-Y^P$. Use $r_{i+1}=r_i+aP$ and (1). The fourth block uses the sum of the next $U$ because $D_{i+1}$ vanishes modulo $u^P$. No higher compatibility is assumed in the calculation.

To compute $d$ locally, let $c$ initially be the previous sibling minus the following sibling in the initial group, cyclically. Pass $c$ unchanged through a digit $a=0$, otherwise pass zero forever. At any parent $d$ equals $a$ times the previous minus following leading sibling difference, less $c$. Indeed the factor $u^{P-Q}$ repeats the reduction modulo $Y^Q-1$ across all $P/Q$ blocks, and that reduction of $T_i$ is $T_0$ until the first nonzero digit has been used, then zero.

For $t\ne0$, even $h$ requires three children of magnitude at least $3^{e_i}$. Odd $h$ requires the two other than index $-a-ts\bmod3$. To verify the index, divide the row by $3^{e_i}$, giving entries $y_k$. The parent sum has enough divisibility by Part L §3 to vanish to both digits after normalization, since $J$ is bounded and $K/P$ grows. Using $3=-\pi^2/\xi$ gives
$$
 t=(-1)^{e_i}(y_2-y_1),\qquad s=e_i t+(-1)^{e_i}y_2\pmod3
$$
for odd $h$. This yields the stated missing child. If $t=0,s\ne0$, use the leading rule with $h+1$ instead. For odd $h$ require all three and for even $h$ any two, now with at least the same magnitude. For two zeros require none. These requirements allow additional nonzero children.

For example, with $b=1$ and $H$ a multiple of three the two inactive siblings have $t=s=0$ by §1, but $d=\pm1$ by (1). Thus their next triples have sum zero and nonzero first moment. Each has exactly two nonzero entries. This uses the second digit.

### 4. Lower bounds on current

At every step continue an existing designated path to a child of largest count of that parity. Start fresh at each required child without a continuation, using its excess parity. Include all initial required paths. At most one path enters any parent. Count and extend terminals as in Part L §§4–5. A path born at $i$ has at least $3^{e_i}/(2\cdot3^{J-i})$ changes at the terminal and has final current capped in scaled units by $C_i=.999/3^i$. Scaling multiplies both potentials and currents by $m$. The strict factor in the cap provides the count margin for Part I as justified in Part Q. The lower bound on current from a terminal parent at potential $V$ is
$$
 f_i(V)=\min(2V/3,C_i V/(V+C_i)).
$$

For a fixed realized tree these lower curves combine in parallel by addition. A unit incoming edge transforms a curve $f$ by the parametrization $(V+f(V),f(V))$. Indeed if $I$ enters at parent potential $W$, then $I\ge f(W-I)$. All curves are nonnegative, nondecreasing and concave, preserved by the transform since a secant slope $s$ becomes $s/(1+s)$. Therefore pointwise minima over all permitted choices are safe, and lower values at knots can be joined by straight lines. This argument needs concavity of the exact lower curves only. Rounded arrays need not themselves be concave.

## Part N. Delayed contributions from missing labels

### 1. Minimality at each level

Retain the hypotheses and notation of Parts L and M with $K=3L$, $g=L-3$, $Q=3^{z+2}$, $R=\mathbb Z_{(3)}$ and $\nu=\nu_3$. Thus
$$
 A=(1-Y^Q)u^g\left(E(u)+\sum_{\ell\ge1}e_{-\ell}u^{-\ell}\right)
$$
where $E(0)$ is a unit, $\nu e_{-\ell}\ge\ell/2$ and the first two valuations are at least two by Part M §2. Use Part K §8 with $M$ now a $Y$-period $3^a Q$ for positive bounded $a$. Part Q justifies its use also for the growing periods in the last comparisons. Part M §1 gives the exact support at the initial split. Every occupied row has two children when $H$ is odd and three otherwise. The comparisons below concern even centers with local lifts to the same primary row. The additional symmetry requirements are dealt with in Part R §2.

For a comparison at period $M$ we may first redistribute each nonzero child at the first split among all its descendants nearly equally, keeping its total and sign. Use transfers in steps of $2(3M)3^{\lceil K/(18Q)\rceil}$. The unscaled differences vanish at orders dividing $9Q$ in $X$, and the remaining primitive orders have totient at least $18Q$. Thus the Fourier calculation of Part K §7 preserves divisibility. These steps times the number of descendants are negligible against the first totals of size $\asymp 3^{K/(6Q)}$. Redistribution does not increase cost. Leave descendants of all zero children untouched.

### 2. A new Laurent expansion

Take $q=3^b$ for $1\le b\le z+2$. Set
$$
  Z=Y^q,\quad V=1-Z,\quad B=Q/q,\quad g=qh+r,\quad 0\le r<q,\quad
  \lambda=\nu h,\quad t_0=1+\lambda .
$$
Write $A=\sum_{s<q}Y^s A_s(Z)$. At an active prefix modulo $q/3$ the arity is $a=1+\lfloor3r/q\rfloor$. Assume $a<3$ and take a missing sibling $s$ at this prefix. In particular $A_s$ vanishes at period $3B$ by integer minimality at the first split.

Why the following leading coefficient is nonzero matters. In the field of three elements, the coefficient block at index $\lfloor r_0/q\rfloor$ of $T_0$ in powers of $u^q=1-Y^q$ is $u^r\overline E\bmod u^q$. All preceding blocks vanish. This projects the support tree down to depth $b$, by successive last-digit binomial tests. Minimality forces support exactly on its active vertices. For arity two the two coefficients sum to zero. Consequently
$$
  R_q=(u^q-V)/3\equiv Y^{2q/3}-Y^{q/3}\pmod3
$$
multiplies this block to a vector with **nonzero** coefficient at every such missing $s$, modulo $u^q$.

Expand the component by $u^q=V+3R_q$ and ordinary projection, obtaining
$$
  A_s=(1-Z^B)V^h\left(E_s(V)+\sum_{k\ge1} c_{s,-k} V^{-k}\right).       \tag{1}
$$
This is a finite expansion with integral coefficients at three. The first possible pole has valuation $t_0$ from the binomial expansion, with one possible competing term as follows.

#### The exceptional term

In Part K (15), after removing $u^g$ from $A/(1-Y^Q)$, a summand of index $k$ is
$$
  3^{k-z-2}\binom Lk\, u^{2-k} B_k(Y) Q/U_Q(Y).
$$
At $\ell\ge r+1$ only $k\ge\ell+2$ contribute to $e_{-\ell}$. If $k\ge r+4$, the falling factorial contains the distinct factors $L-j$ and $L-r-3$ of valuations $z$ and $b+\lambda$. The loss from the reciprocal is at most $\lfloor(k-2-\ell)/2\rfloor$ by Part K §5. Using the digit sum $s_3(k)$ in the factorial, the resulting lower bound is
$$
 b+\lambda-1+(\ell+s_3(k))/2.
$$
For powers of three $k\ge9$ gain one more by taking a factor of index $j+3$ or $j+6$ different from $r+3$. Thus the valuation is at least $b+\lambda+\lceil\ell/2\rceil$.

Only $k=r+3,\ell=r+1$ remains. Here $B_1(1)=0$, $B_2(1)$ is a unit by Part K (8), and $B_{k+2}(1)=-3B_k(1)$ for $k\ge1$ by $(X^2-X)^3=Y^2-Y-3Y(X^2-X)$. The extra term vanishes for even $r$. For odd $r$ it is
$$
 C=3^{r+1-z}\binom L{r+3}(-3)^{(r+1)/2}B_2(1).
$$
Write $p=\nu C$, taking infinity for zero. We have $p\ge\max(2,r+1-z+(r+1)/2)$, using Part M §2 at $r=1$ and the preceding estimates for the other summands. In the tests, if this bound is not enough, only $z=1$, $r=1,3$ with $L\equiv r+3\bmod9$ are used. Here the binomial coefficient is a unit. Put $t=\min(p,t_0)$. For now omit possible cancellations $p=t_0$. Part P specifies where a surviving sibling can still be counted.

#### Pole bounds

For the analytic part combine $u^r E$ with the terms of index $\ell\le r$ after multiplying by $u^r$. In $(V+3R_q)^h$ a contribution to pole $k$ uses index $i\ge k$ and has valuation at least $t_0+i-1-\nu i$. For $i=k=3$ there is an extra factor of three since $R_q^3\equiv Z^2-Z$ vanishes at $V=0$ modulo three. For $\ell>r$ use $d=\lceil(\ell-r)/q\rceil$ and write $u^{g-\ell}=u^{qd+r-\ell}(V+3R_q)^{h-d}$. A contribution requires $i+d\ge k$ and gains at least $i$ beyond the coefficient already bounded. The exceptional term has $d=1$.

It follows that
$$
 \nu c_{s,-1}=t,\qquad \nu c_{s,-k}\ge t+\lceil k/2\rceil\quad(k\ge2). \tag{2}
$$
Indeed the unique smallest contribution for $t=t_0$ is $3h$ times the nonzero cyclic sibling difference above, up to a unit. For $p<t_0$ it is $C$ times the coefficient of $u^{q-1}$, the all-ones vector modulo three. The inequalities for higher poles apply to all components, with only a weak inequality needed on the first. In particular the gain beyond $t$ is strictly larger than $\lfloor(k-1)/(2B)\rfloor$ for $k\ge2$.

### 3. Why it remains zero

We show that $A_s$ vanishes at period $3^t B$ if $t$ is bounded, under either of the following additional conditions when $t\ge2$.

* $r=0$.
* $H$ is not congruent to three modulo six.

Let $1\le l\le t$. In the quotient by $U=(1-Z^{3^lB})/(1-Z^B)$, division by $V^k$ costs at most $l+\lfloor(k-1)/(2B)\rfloor$ powers of three. Indeed each of the $l$ cyclotomic factors has constant three in $V$, other coefficients below its degree divisible by three, and degree at least $2B$. Thus the coefficients of $3^l/U$ lose at most $\lfloor i/(2B)\rfloor$ at degree $i$. Use its truncation through degree $k-1$ to make a multiple of $U$ agree with a constant through that degree. This gives the division bound. By (2) we may replace the parentheses of (1) by an integral polynomial $F_s$ at period $3^lB$, with the factor $1-Z^B$ killing the lower roots.

**Single active residue.** When $r=0$ all components have this integral representation and only one residue is active modulo $q$. In the quotient by $(1-Y^{3^lQ})/(1-Y^Q)$, the sum $\mathcal F=\sum_sY^s F_s(Z)$ is a unit. Evaluate at primitive order $3Q$ and use the exact valuation $Q+g$ of $A$ by Part L §2, since $qh=g$. The quotient modulo three is local, so the unit lifts by the determinant test. If a missing component were nonzero, move every component to the active residue by a shift, choosing a $Z$-translation so two entries of opposite signs collide. This is possible since every component sums to zero. The new $\mathcal F'$ has the same value at one modulo $3^l$. Lift $\mathcal F'/\mathcal F$ with value exactly one there by adding a multiple of the defining polynomial. Multiplying $F$ by this lift in $Y$ realizes the rearrangement, preserving the primary and strictly reducing cost. This contradicts §1.

**Other prefixes.** Suppose the first nonzero occurrence has $2\le l\le t$. Set $P=3^{l-1}Q$, $n'=P/q$. As $F_s$ vanishes at roots of $(1-Z^{n'})/(1-Z^B)$, monic division gives
$$
   Y^s A_s(Z)= (1-Y^P)Y^s V^h G_s(Z)
$$
at period $3P$ with $G_s$ integral at three. Delete the component. We compensate at the occupied siblings so that after removing $1-Y^P$, the total difference has valuation at least $g+1$ at a primitive $3P$-th root, in $u$ units.

At every occupied sibling $i$ construct a polynomial $D_i(Z)$ supported modulo $n'$ on descendants of nonzero children of the initial split. It has even integer coefficients, valuation $h$ in $V$ units, and arbitrary nonzero leading digit. Write
$$
 h=2n'e+n'c+d,\qquad c\in\{0,1\},\quad 0\le d<n'.
$$
Take $2\cdot3^e(1-Z^{n'})^c$ times a lift with coefficients $0,\pm1$ of a field polynomial of exact order $d$. Such a polynomial exists on these parents. The digits through width $B$ require the remaining arities of the minimal tree. The next requires $1+((H-1)\bmod3)$ children. These are available since only odd $H$ divisible by three would need three and supply two. All later descendants are available. At each step use any required number of allowed children, solving the binomial tests by the invertible small Vandermonde matrix. Choose the overall sign freely.

The quotient $D_i/V^h$ matters only modulo $V$, since $V$ has $u$-valuation $q$. After removing $V^h$ the needed matching is modulo $u^{r+1}$. The sibling monomials have a common factor times $(1-u^{q/3})^k$ over the field, $k=0,1,2$. Only the first $a$ coefficients in $u^{q/3}$ matter. The $a$ occupied siblings interpolate the missing one. Thus adding $(1-Y^P)\sum_iY^i D_i$ with suitable signs or omissions achieves the required valuation. The changes sum to zero under each affected parent, with sizes $O(3^e)$ negligible against the redistributed entries in §1. They preserve signs and cost there.

At primitive order $3P$ the center after redistribution has valuation $Q+g$ by Part L §2. The remaining difference can therefore be realized by multiplying the full polynomial by
$$
 1+u\,\frac{1-Y^P}{1-Y^Q}J(Y)
$$
for a suitable polynomial $J$ over $R$. At lower roots outside $Y^Q=1$ the multiplier is one. On $Y^Q=1$ the center already vanishes, and at one the primary is unchanged. This realizes an even integer center of strictly smaller cost, again a contradiction.

### 4. The next copy

Set $P'=3^tB$. By §3 the missing component is divisible by $1-Z^{P'}$ as a polynomial. Rewrite it as
$$
 A_s=(1-Z^{P'})V^{h-1}\left(E'(V)+\sum_{k\ge1}e'_{-k}V^{-k}\right).
$$
In (1) multiply the parentheses by $V$ and divide by $(1-Z^{P'})/(1-Z^B)$. The reciprocal estimate from §3 and (2) show that the constant is a unit and $\nu e'_{-k}\ge k/2$. Apply Part L §3 anew. Its initial remainder is $(h-1)\bmod P'$, with height $1+\lfloor(h-1)/P'\rfloor$. The corresponding layer in the full problem is $t$ and its actual parent divisibility is sufficient by Part K (20). This gives a new contributing tree **inside each missing sibling**. The first roles at the distinct missing siblings of the original tree are disjoint.

The two-digit rule can also be used if the initial remainder is at least two. The one possible power of three in $e'_{-1},e'_{-2}$ suffices because the remainder multiplies the Laurent series before reduction through two digits. No minimal-support hypothesis is imposed in the new tree. On a group with final arity one all possible leading triples, up to rotations and multiplication by a unit, are $(1,0,0),(1,1,0),(1,1,2)$. At arity two or three they are $(1,2,0)$ or $(1,1,1)$ respectively. Take the least among them and permit every second digit. Part O justifies the use of both digits at smaller remainders.

## Part O. A second delay

Here we justify two details of the first projection and give a second projection where needed. Write $d=\nu_3(H-1)$ and $H=1+3^d c$ where $c$ is a ternary unit. These parameters refer to the height, separate from the digit count in Part K.

**Both digits at small remainder.** In Part N (2) the gain beyond $t$ is at least $1+\lfloor k/2\rfloor$ for $k\ge3$. At $k=3$ use the indicated extra factor on $i=3$, and for $i\ge4$ use $i-1-\nu i\ge1+\lfloor i/2\rfloor$. For a lower original term in block $d'$ the gain is at least $\lceil(3(d'-1)+1)/2\rceil+i$ unless exceptional, when it is at least $i$ and $d'=1$. At $k=2$ if $h\equiv1\bmod3$ the gain is at least two. The terms of indices two and three in the analytic expansion now involve $h-1$, and $t=1$ with any exceptional term of valuation at least two. Thus after the reciprocal in Part N §4 the second negative coefficient always has valuation at least two. The first has valuation at least two whenever the new remainder is zero. This suffices through two digits even at remainders zero and one.

### 1. Minimality at the first delayed split

Use this iteration for $j=0,w=1$, first with $H\equiv1\bmod9$. Part P §4C gives the precise donor check for the other heights used at $z=1$. First use a missing class at $q=Q$ or another $q\mid Q$ with $r=0$. In particular use $q=3$ for $z\ge2$. Let $h=g/q$, $t=1+\nu h$, $P'=3^t Q/q$. The new exponent is $g'=h-1$ and the first split is at $Y$-period $3qP'$. Suppose a different even integer projection in this component agrees through the leading uniformizer at its first split and is strictly cheaper. Both projections vanish at period $P'$ in $Z$. Their difference is $(1-Z^{P'})D(Z)$ with $D$ of $V$-valuation at least $g'+1=h$ at primitive order $3P'$. Here and below $V=1-Z$. The variation in the full center after removing $1-Y^{qP'}$ therefore needs just one matching coefficient through $u^g$.

Use one original occupied $q$-sibling as in Part N §3 to supply that one coefficient at no cost. All arities of the needed donor are available since the next digit of $H-1$ is zero. Eliminate the remaining difference with the multiplier there, preserving primary data. This contradicts full minimality. Thus this delayed component also minimizes its own first split and has an exact regular support tree. The same reasoning lifts a subsequent improvement made inside the delayed tree, provided the difference after removing the new geometric factor has $V$-valuation at least $g'+1$. For a redistribution inside a delayed donor label one can first redistribute in the full center by the transfer argument at its absolute first split, preserving the original zero components and all earlier nonzero sums. The delayed and original donor labels are disjoint.

### 2. A tail estimate after projection

We need the next missing-sibling test inside such a component. For an inner divisor $q'$ of $P'$, write $g'=q'h'+r'$ and put $a=q(r'+1)$, $d'=\nu h'$. In the uses below $r'+1\ge3^{t-1}$. In the original expansion use the falling factorial argument of Part N §2 with the distinct factors $L-j,L-a-3$. It gives
$$
 \nu e_{-\ell}\ge b+d'+\lceil\ell/2\rceil \quad (\ell\ge a+1)
$$
apart from a possible scalar $C_a$ at $\ell=a+1$ when $a$ is odd. The actual valuation of $g-a$ is $b+\nu(q')+d'$ and this **stronger** value is available in place of $b+d'$ throughout. Also $\nu e_{-\ell}\ge b+t-1+\lceil\ell/2\rceil$ for every $\ell\ge1$ by the same argument with $a=0$. The coefficient $C_a$ is as in the formula of Part N §2 with $r$ replaced by $a$.

Set $D=\nu(q')+d'$. To reach an inner negative coefficient of index $l\ge r'+1$, the outer pole order $k$ before multiplying by $V$ must be at least $l+1$. The reciprocal after projection costs at most $t+\lfloor(k-1-l)/(2B)\rfloor$.

* In the analytic part $i\ge k\ge r'+2$ in the binomial expansion of $(V+3R_q)^h$. The falling factorial includes $h$ and $h-r'-1$, giving valuation at least $t-1+D+(i+s_3(i))/2$ before the reciprocal.
* For an old negative term of block $A=\lceil\ell/q\rceil$ we have $i+A\ge k$. If $A\le r'+1$, the binomial factor of index $i$ for $h-A$ includes $h-r'-1$. Its contribution, including the $3^i$, has valuation at least $D+(i+s_3(i))/2$ besides the old coefficient bound $b+t-1+\lceil\ell/2\rceil$.
* For $A\ge r'+2$ use the stronger old bound with $a$ and gain $i$ beyond it. Here $\ell\ge q(A-1)+1$, $A-1\ge3^{t-1}$, so $b+(\ell-A+1)/2\ge t$.

These give $\nu e'_{-l}\ge D+\lceil l/2\rceil$ apart from $C_a$. For this term only $A=r'+2$ occurs. The term $i=0$ at the largest pole of that index gives $C_a/3^t$ times the projected coefficient of $u^{q-1}$ at $Z=1$, a unit. All terms with $i>0$ must still be accounted for. They behave as this extra scalar at block $r'+2$ times a unit expansion of $(V+3R_q)^{h-r'-2}$, so poles of index $l\ge r'+1$ from it have valuation at least
$$
        \nu C_a-t+\left\lceil (l-r'-1)/2\right\rceil .
$$
For $l=r'+1$ all other contributions from it have an extra factor of three. In the next projection an index $l>r'+1$ in the first block gains at least one, and any block number $A'\ge2$ requires $l-r'-1\ge q'(A'-1)$. This gives the higher-pole bounds used in Part N (2). Hence the next trigger uses $1+\nu h'$ with a possible competing scalar of valuation $\nu C_a-t$. At a tie with just one occupied sibling take one of the two new trees. The scalar term has equal nonzero residues at the two missing siblings and the cyclic sibling differences have opposite nonzero residues. Thus at least one pole survives at the predicted valuation. Both components can still be compared through the preceding zero levels, where the bound on the valuation suffices.

### 3. Where to iterate

For $z\ge2$, take the first missing $q=3$ components. Their $g'=3^{z-1}-2+3^{z+1}(H-1)$ has first residue $3^{z-1}-2$ modulo $P'=Q$. Its final three arities are one. Use $q'=Q,Q/3,Q/9$ separately in disjoint missing siblings. In all three cases $a=3^z-3$ is even, so there is no exceptional scalar. The outer height is $1+(H-1)/3$, odd and one modulo three for $d\ge2$, so the donor argument works. The three absolute triggers are $d+1,d+2,d+3$.

For $z=1$ take all three outer levels $q=Q/3^\beta$, $\beta=0,1,2$. Then $t=1+d+\beta$, $P'=3^{d+1+2\beta}$ and $g'=3^{d+\beta}c-1$. When $\delta=\nu(c-1)\ge1+\beta$, all last $1+\beta$ arities are one. Take the inner last levels $q'=P'/3^\alpha$, $0\le\alpha\le\beta$. Now $a=Q3^d$ and the outer height is even. The competing scalar has valuation at least $3(a+1)/2-1$ before the first reciprocal. It cannot affect small delays. Even for a tie at a very long delay there is at least one surviving sibling per occupied parent. The nominal inner delays are $\delta-\beta+\alpha$.

## Part P. Finite inequalities for the current

Use Part L §4 for $j=0,1$ at even $v$. We prove that the branch and continuation choices of Parts L–O give $\theta\ge.16$ for every admissible height. The check of finite inequalities is part of the proof. All comparisons use integer arithmetic. Part Q justifies the estimates for growing parameters.

### 1. Currents and safe finite arithmetic

Scale actual currents and potentials by $m$. A path born at absolute layer $i$ has a cap $C_i=.999/3^i$. After the extension procedure, its current at the original terminal parent potential $V$ is at least
$$
       \min(2V/3,C_i V/(V+C_i)).
$$
The proof and construction are in Part L §5. This remains true with unequal terminal depths, because extensions below one terminal cannot decrease the potential at any original parent. Keep distinct paths, including both signs from the initial split. Every indicated new branch is in a residue disjoint from all other retained branches at its point of insertion. A continuation always stays below its first label. Extra qualifying children needed for a parity sign can be kept even if ignored by a lower bound.

Suppose $\theta<.16$. The center potential exceeds $m(.75-1.75\cdot.16)=.47m$. Thus it suffices to get scaled entering current at least $.16m$ at $.47m$. Parallel branches add. A unit incoming edge transforms a lower response $f$ by the parametrization $(V+f(V),f(V))$. This follows from $I\ge f(W-I)$ for incoming current $I$ at potential $W$. Nonnegative increasing concave functions with value zero at zero are preserved by both operations and by pointwise minimum. An edge transforms a secant slope $s$ to $s/(1+s)$.

The two checkers use integer units $10^{-11}$. At any grid potential a downward-rounded lower bound $y$ permits the point $(V+y,y)$ for the incoming edge, even if $y$ is below the true curve there. Connect such points by secants and round down again. Concavity is needed only for the underlying exact lower responses. The grids in the two programs include the exact three comparison inputs. The transcripts report excess in scaled units, so a displayed numerator is divided by $25\cdot10^{11}$ before comparing to zero. No floating point decides a pass.

Two comparisons will abbreviate arbitrarily long trees. An exact response at a node satisfies $f(V)\le2V$, by the unit edges and terminal cost at least $1/2$. This also follows for the test-current lower responses by their derivation. If one full ternary level is inserted at that node, the following two rules hold.

* With caps unchanged, three copies behind unit edges supply at least $3f(V)$ at $3V$, since $3V-f(V)\ge V$. This property propagates up through parallel sums and incoming edges if the insertion occurs on every branch below the comparison point.
* With all downstream caps divided by three, the response of each copy before the added edge is $f(3V)/3$ by homogeneity. At the original $V$, sending $f(V)/3$ into each copy leaves at least $V/3$ after the edge. Thus the original lower bound remains valid. This insertion can be made in just one subtree. It explains how a later onset can provide as much guaranteed current as an earlier one.

Apply these comparisons to the underlying curves, then use the rounded grid for a lower bound on the smaller tree.

### 2. First test

The first program `check.py` builds masks from all $9^2$ small normalized zero-sum rows for each height modulo six, by division in the quadratic ring, and constructs transitions by trying all 27 triples in the binomial coordinates. It retains all orientations and units and takes a minimum after the incoming edge. These are precisely the relaxations of Part M. In a delayed group the leading triple need not have minimum support, so test every triple at the requisite order, allowing all second digits. At an original group use one of two separate bounds. Keep only the occupied original bases and use the delayed siblings there, or include the entire original group in the two-digit argument and omit those last delayed siblings.

The first tree has successive arities
$$
 1+j,\quad 3\text{ repeated }z-1\text{ times},\quad
 1+((w-1)\bmod3),\quad 1+\lfloor(w-1)/3\rfloor .
$$
At a missing sibling on level $b$, write $q=3^b$, $g=qh+r$. Use the trigger of Part N with $t_0=1+\nu_3 h$. If the lower bound on the possible exceptional scalar for odd $r$ is too small, only use $z=1$, $r=1,3$, $L\equiv r+3\bmod9$ with the unit binomial there. Omit a possible tie. The code may decline to use other contributions. A trigger at $t$ gives a new tree at absolute layer $t$ with base $3^tQ/q$ and exponent $h-1$.

The test at depth $J$ uses only $H\bmod 2\cdot3^J$. Indeed adding $2\cdot3^J$ adds a multiple of $2\cdot3^J Q/q$ to $h$, preserving the decision to use an onset through $J$ and the new remainder and height through $J-t$. At the last digit no further height digit beyond parity is used. At $z\ge3$ reducing to $z=3$ is valid by insertion on every retained branch by §1. In particular at the first digit the shifted remainder starts with one followed by the run of twos in ternary. At either final digit the high parameters are independent of $z$ and the possible odd exceptional scalar is beyond five levels.

At $J=1$ test all 108 parity-matched starting cases. Replace each miss by its three disjoint extensions at the next stage. This covers $36\cdot3^5=8748$ formal classes with possibly unequal frequencies. There are just 25 cases remaining.

| $z$ | $j$ | $w$ | $H\bmod486$ |
|---|---|---|---|
| 1 | 0 | 1 | 1, 55, 109, 163, 245, 247, 253, 271, 325 |
| 2 or $\ge3$ | 0 | 1 | 1, 163, 253, 271, 325 |
| 2 or $\ge3$ | 1 | 1 | 82, 244 |
| 2 or $\ge3$ | 0 | 2 | 244 |

### 3. A simpler lower bound for the remaining rows

The second program `repeat.py` takes $d=\nu_3(H-1)$ and $c=(H-1)/3^d$. At a nonzero leading base in a tree starting at layer $i$ choose $n$ initial paths. For three further levels choose nested required parents with counts $m_l$, and $b_l$ fresh paths at each such parent in level $l$, $1\le l\le3$. If the starting height is $h$, the routine named **fixed** uses
$$
   h_l=\lfloor h/3^l\rfloor,\quad n=3-(h\bmod2),\quad
   m_l=\prod_{a<l}(1+(h_a\bmod3)),\quad b_l=2-(h_l\bmod2).
$$
At most one incumbent is present at a parent. The routine **birth** can always take $n=2$ and $m_l=b_l=1$. Take $n=3$ there if the initial height is even.

With $y_l=m_l b_l/3^l$, set
$$
 T=n+\sum_l y_l,\qquad
 D_0=\sum_{l=1}^3\left(1+\sum_{a=l}^3 y_a/m_l\right).
$$
At base potential $V$ a lower bound on current before the incoming edge is $C_i T\alpha$ whenever $0\le\alpha<1$ and
$$
 V\ \ge\ C_i\bigg(\alpha D_0+\max\left(\tfrac32\alpha,\frac{\alpha}{1-\alpha}\right)\bigg).   \tag{1}
$$
Give each charged path test current $\alpha$ times its birth cap. Along any path, the edge to a level-$l$ parent carries at most $\alpha C_i$ from one earlier path and at most $\alpha C_i\sum_{a\ge l} y_a/m_l$ from later charges, by the regular retained leading subtree. An edge outside that subtree can only have the earlier path. If actual total current were smaller, descend from the base through edges with current below their allocation. The terminal parent would have potential sufficient for its individual allocated current by (1) and §1. This is impossible. The increasing inverse of (1) is concave. The checker uses binary search for $\alpha$ rounded down to the grid scale.

A missing class at a trigger with $p$ initial full levels and $b+1$ remaining arities has its own incoming edge in addition to those $p+b+1$ levels. When the exponent is $3^p c-1$, the final arities are the $b+1$ low digits of $c-1$ plus one, and the height is $1+\lfloor(c-1)/3^{b+1}\rfloor$. The routine **c_branch** uses these arities and just the parity of that height. When even less information is needed, **whole** keeps one child at every remaining arity.

### 4. The three groups

#### A. $z\ge2$ and $(j,w)=(1,1)$ or $(0,2)$

Here $H$ is even, $d\ge4$ and $c$ is odd. The original core height can be replaced by $1+3^4$ through three further levels. The first missing classes, $3-(1+j)$ in number, have delay one and new base $Q$. Their initial arities are $2$, then $z-2$ threes, then $w,1,1$. Use height $1+3^3$ through three further levels since the actual height is $1+(H-1)/3$.

At $q=Q,Q/3$ both remainders are $r_0=3^zw+j-3$, odd. The binomial coefficient $\binom L{r_0+3}$ is a unit since $r_0+3<Q$ and $L$ agrees with it modulo $Q$. Thus the competing valuation $p=3(r_0+1)/2-z$ is the same at both levels, at least ten. The nominal delays are $d+1,d+2$. Both actual delays are at least five and at most one level can tie. On the final level, with one active sibling, a tie leaves one of the two missing siblings. On the preceding level with arity $w$, a tie leaves at least $2-w$ missing siblings with nonzero contribution. Indeed for width one the opposite residues give one as above, and for width two the lower bound is zero. Therefore one may take, per active parent at each level, the two numbers $(1,3-w)$ or $(2,2-w)$ at the last and preceding splits respectively. These are the two cases in **mixed**.

At actual delay $t$ the exponent $h-1$ starts with at least $t-1$ digits two. Use only these full levels, then one or two singletons, then the universal **birth** bound. It suffices to put $t=5$ by the second insertion rule. Increasing $z$ uses the first rule as before.

#### B. $z\ge2$, $j=0,w=1$

Here $d\ge2$ and $c$ is even. The final two splits of the original tree have arity one. For $\beta=0,1$ their missing components at $q=Q/3^\beta$ start in layer $d+1+\beta$ with $d+\beta$ full levels followed by $\beta+1$ arities of $c-1$. Use **c_branch** at each. The two missing components at $q=3$ start in layer one and have height $1+(H-1)/3$, with arities $2$, then $z-2$ threes, then $1,1,1$.

Part O applies in each of these last two components. Its second projection with $\beta=0,1,2$ uses the final three arities one. There is no exceptional scalar, since $a=3^z-3$ is even. The two missing siblings at each have absolute start $d+1+\beta$, now with $d-1+\beta$ full levels followed by $\beta+1$ arities of $c-1$. Use **c_branch** again. The old and new **fixed** bases stop after their own three levels. The extra contributions all lie outside those bases.

#### C. $z=1$, $j=0,w=1$

Here $d$ can start at **zero**. Use $q=Q/3^\beta$ with $\beta=0,1,2$ as in B, now at all three original levels. Each of the two missing classes has exponent $3^{d+\beta}c-1$, delay $t=d+1+\beta$ and base $3^{d+1+2\beta}$. Put $\delta=\nu_3(c-1)$. If $\delta\le\beta$, use **c_branch** immediately. Otherwise the final $1+\beta$ arities are one and the height is even. Use **birth** with three initial paths. At each of these final arities, starting with the last one and going back through $\alpha=0,\ldots,\beta$, count at least one of the two new missing siblings by Part O.

Here are two details about the range of the iteration. Even for $d=0$ the needed original donor uses $1+((H-1)\bmod3)$ children. In the only such class $H\equiv245\bmod486$, so this is two and there are two. At $d=1$ or higher one suffices. The outer height of the iterated tree is even, so all three of its own first children are available at a donor. The special scalar has valuation at least $3(Q3^d+1)/2-1$ before the first reciprocal. After subtracting $t$ this exceeds five for every $d$. Thus the actual inner delay is at least
$$
                    s=\min(\delta,3)-\beta+\alpha\ \ge1 .
$$
The new exponent has at least the actual delay minus one full levels, followed by $\alpha+1$ levels where a single child suffices. Apply the second insertion rule to use just $s-1$ full levels and **birth** at $t+s$. The check only ever charges one of these siblings, even when both are guaranteed.

### 5. Finiteness and replay

For B and C only $d$ capped at five and $c\bmod54$ are needed. Indeed the **fixed** height uses just its residue modulo 54 and the **c_branch** high digits and parity are determined by $c\bmod54$. The truncated $\delta$ is determined as well. If $d$ increases above five each affected tree gains exactly one full level for each added unit of delay. In C the inner contributions below that full level scale with their parent. Apply the second insertion rule there too. To list the possible inputs it suffices to run the even ternary units $c$ modulo 486 at each capped $d$, retain those with $1+3^dc$ in the given classes, and then reduce $c$ modulo 54. Increasing $z$ above three inserts full levels through both core and shifted trees, scaling $m$ in the same proportion. This proves that the finite lists cover the indicated infinite families.

The calculation in `repeat.py` gives 136 positive comparisons out of 136, testing all the selected families with the relaxed counts in §3. The first calculation verifies containment of all remaining classes in the displayed set and the second checks that entire set. Run the scripts with argument 9 as in the reproducibility section. The argument selects the grid. The tests require assertions to be enabled.

## Part Q. Depth and count margins

### 1. Arithmetic size

Use $v,K,N,\mu,Q,m,H$ as in Parts K–L, and $\ell=\lceil\log_3(2K)\rceil$. Where $w=1,2$ and $H=1+3^dc$ in Part P, the relation
$$
 2^v=1+3j+3^{z+1}w+3^{z+3+d}c
$$
shows $d=o(v)$. We give the argument because both growth and the absence of an effective starting point matter here. For any positive integers $b_v=2^{o(v)}$ with $b_v\ne2^v$ eventually,
$$
                   \nu_3(2^v-b_v)=o(v).
$$
Apply the Subspace Theorem (Evertse, Theorem 1.1) to $x=2^v$, $y=x-b_v$ with $x,x-y$ at infinity and $x,y$ at two and three. The product is at most $|b_v|3^{-\nu_3(y)}$. Passing to a primitive pair cannot increase it, since the finite factors only use two and three. A subsequence with valuation at least $\epsilon v$ would give an upper bound by a negative fixed power of height. Finitely many rational lines cannot accommodate $y/x\to1$ while $x\ne y$. This also rules out infinitely many rescaled pairs of bounded height.

Here $3^z=O(v)$, so take $b_v=1+3j+3^{z+1}w$. When $z=1,j=0,w=1$ the oddness of $H$ makes $c$ even, hence $c\ne1$. Add $3^{z+3+d}$ to $b_v$ and repeat to get $\delta=\nu_3(c-1)=o(v)$.

In the delayed construction all initial absolute levels $i$ and all levels before final path extensions are $O(1+d+\delta)$, omitting $\delta$ in families where it is unused. In particular every required cycle period $M$ in the center is $K^{o(1)}$. This includes the fixed finite screening. Thus $M\mid\mu$ by Part K (2) for sufficiently large $v$, and the alternating sums at these levels vanish. The comparisons in Part N §1 still hold. Now $MJ=o(D/M)$ in Part K §7, and $3^{K/(2M)-O(1)}$ dominates the next lifting cost and all fixed polynomials in $K$. Sign-preserving redistribution works for the same reason. For a nonzero label at period $M_0$ of size at least $3^{K/(2M_0)-O(1)}$, the steps at period $M$ are bounded by $6M3^{\lceil K/(6M_0)\rceil}$, much smaller than its size divided by $M$. The compensations one level or more below that label are also at most a polynomial in $M$ times $3^{K/(6M_0)+O(1)}$.

### 2. Count margins

In an original or shifted copy with base $B$, starting at absolute level $t$, each parent at relative level $k$ has actual $Y$-period $P=Q3^{t+k}$. Its height is $K/(3P)+O(1)$ and the exponent $e$ for integer child divisibility is $K/(6P)+O(1)$. Indeed at each projection the new exponent is the old exponent divided by a power of three and rounded down, less one. There are at most two such steps. The new base contributes one unit at its first level. This proves the estimates uniformly, and Part K (20) gives much more than the required $e+2$ on the parent. The arguments of Part L §3 operate at each individual period and need no further uniform estimate.

After selecting distinct paths to unequal terminal levels, repeatedly extend any path of actual birth $i$ whose current exceeds $.999/(m3^i)$ through a largest child of its designated parity, recomputing currents. Use exactly the monotonicity argument of Part L §5. No path needs more than $O(m3^i)$ additional steps, by total voltage drop at most $3/4$. Thus every resulting depth is $K^{o(1)}$. The terminal parity count at each label satisfies
$$
 \log_3 B_{\rm label}\ \ge\ K/(2m3^i)-K^{o(1)} .
$$
This follows by the initial excess of at least $3^e/2$ and loss by at most three at each continuation. Either selected parity suffices as a lower bound for the majority count. Both signs occur globally already at the first split. With $\lambda_i$ the current of the extended path, the difference between $\log_3 B_{\rm label}$ and $\lambda_i K/2$ dominates $1000A_*$ in Part I (1). The cap margin is a fixed fraction of $K^{1-o(1)}$.

### 3. Sign existence with these depths

The existence implication of Part I, with $\theta\ge.16$, still applies for $\max d_i=K^{o(1)}$. Here is the accounting for this use. Retain the definitions of $h=\max d_i+5\ell$ and $A_*=h+\ell+2$ there. In particular $h,A_*=K^{o(1)}$.

1. The interpolation bounds in Part G (5) and (7)–(12) include the actual depth explicitly. For Part G (5) use $r=2$, so the allowance is $80A_*$. Each required progression still contains more than $K+2$ sites. The proof uses the cumulative rounding error at most one per subtree, with losses linear in depth, independently of the number of labels.
2. In Part I §2 the largest step is $\exp(o(K))$. All placements fit since the center budget is at most $3^{.18K}$ and $n\ge2^K$. The bounds $\rho\le.63$ and $\pi_c\le.47$ leave a fixed positive multiple of $K$ above $100A_*$ in both transfers. The displacement of the one reserved change remains $O(3^{\lceil .6304K\rceil})=o(n)$.
3. Full expansion to depth $h$ leaves earlier potentials unchanged. There are at most $3^h$ fine counts. In (5) of Part I every intended share is at least $3^{\lambda_i K/2+1000A_*-h}$. Even the sum of all rounding errors in its label is at most $3^{\lceil\lambda_i K/2\rceil+80A_*+h}$. Thus the available margin suffices uniformly.
4. The quotient on the main differences is unchanged, with the same denominator estimate. The count factors contribute at most $O(K3^h)$ to its logarithmic size. Therefore $A_0\le3^{5A_*}$ still holds. In Part I §5 the sup estimate for the centered phases is bounded in square by $O(K^{12} A_0/b_{i,j})$ on each progression. The share bound above gives $o(A_0^{-2})$ uniformly.
5. The auxiliary depth $\lceil K/10000\rceil$ exceeds $h$. The progression lengths for the polynomial argument have the same exponential rates, and the interpolation loss on the whole tree in Part I §5 is now $O(A_*)=o(K)$. The bound $.6303K$ still holds for all large $K$, since $.63+.0002<.6303$. Every fine progression still contains a full period. The descent of Part I §6 only needs $h-d_i\ge5\ell$.
6. In Part I §7 the real error after subtracting the mean is controlled by the product of the uniform sup and $A_0$, already $o(1)$. There is no separate sum over all fine labels in this estimate. The probability lower bound remains strictly positive. Main completion and the exclusion of reflections use the actual center sites, unchanged budgets and the same derivative allowance as in Part F.

Use the paired version with reversed fine counts and columns as in Part I. The active labels selected here have no fixed member. The interpolation and quotient bound apply to the full tree. On the other side of a pair the polynomial second differences in Part I §5 extend by reversal, so the coefficient and period bounds are the same. The derivative condition is automatic. This extension of Part I concerns existence alone. Its counting estimate and the running time for the test with supplied data are used only at the depths originally specified.

## Part R. The full ternary test

### 1. From a passing list to the projection argument

For sufficiently large $v=\nu_2(n)$ let $K=2^v-1$, $N=2^K$, $N\le n<2N$ and $3\nmid n$. Put $b_*=\lceil .471K\rceil$, $R_*=3^{b_*}$. We prove (III) sufficient at this size. Part J §1 gives the time bound $2^{O(K^2)}$ with $H=b_*$. The same proof also completes Part F Theorem 1 with a literal center at equality.

Necessity follows exactly as in Part J §1 by orienting at $-1$. Conversely assume a passing list and a failure of the sign conclusion. Use Part F and Part J §2 to restrict to the small window and orient the primary row as in Part L. Put $D=3^{(K-1)/2}$ and $Z_r=(A_r-S_r)/2$. The total variation of $Z$ is at most $(n-N)/2$. The center has net zero. Write $M$ for the remaining budget per parity there after paying the exact primary main costs. Then the variation of $Z$ over the center is at most $2M$.

We may suppose $3^{1+\nu_3(\mu)}\ell^5>K$, where $\ell=\lceil\log_3(2K)\rceil$ and $\mu$ is the even number of center sites. In fact if not, take $q=3^{2+\nu_3(\mu)}$. We have $n=3\mu\pm2$, so $n\bmod 2q$ lies between $q/3$ and $2q-q/3$. Indeed $3\mu$ is $2q/3$ or $4q/3$ modulo $2q$. Also $K/q\ge\ell^5/3\ge10^5\ell$ eventually. Thus Part J Theorem 1 applies at a depth at most $\lceil4K/9\rceil\le b_*$. Projection of a passing list preserves the congruence, divisibility, reflection and cost inequality.

Thus we have Part K (2). Failure implies there is no short profile with the strict margin of Part A. All the hypotheses of Part L §1 hold, taking the first source of masses there. The orders of the low cycles used by Parts L–P divide $R_*$ by Part Q. Part P gives $\theta\ge.16$ in the cases $v$ even, $j=0,1$. We spell out the symmetry argument and the remaining exponents before making the substitutions.

### 2. Preserving reflection in the comparison

Rotate by the negative of $(n-1)/2$ calculated on the odd cycle, so reversal is $Y\mapsto Y^{-1}$ in the center. All the compared centers must be antisymmetric. In Part N §1 use the reflection version of Part K §§7–8. The argument in Part M §1 gives the same first minimum.

The subsequent comparison operations also preserve the flag.

* Redistribute the high totals within a nonzero label and use the exact negative reverse in its mate. A fixed label cannot have a nonzero total. The transfer steps work on each of the two sets of descendants.
* For the single active residue argument in Part N the active residue is zero, by uniqueness. Move opposite components into zero by opposite shifts. The component already in zero is nonzero and antisymmetric, so a collision of opposite signs can still be ensured. The new center has the required symmetry.
* For deletion by compensation, use multiples of four in the donor construction, in place of two. This only multiplies an available field unit by a unit. If the class being deleted is not fixed, delete it and its mate, using the negative reverse of the comparison increment on the mate. Donors are occupied, so cannot touch either of these missing classes. They can coincide with their own reversed supports, but the bound on their sizes still works after addition. If the class is fixed, average the increment with its negative reverse. This deletes it once and all donor increments remain even. The valuation comparison at primitive order is preserved by reversal and by division by two.
* The iterated argument is used inside original missing classes with $r=0$ and a unique occupied sibling. The outer missing classes are nonfixed. Replace a delayed first split by a cheaper minimum there and by the opposite minimum on its mate, using reflected donor increments as above. The same applies to a deletion inside it. In particular no symmetry constraint is needed on the individual delayed minimum.

The resulting center and primary data can always be completed using Part K §7. Equivalently a lift over the localization can first be averaged with its negative reverse, since two is a unit. For paths take all qualifying children when needed, with mirrored continuations and extensions. A nonzero starting label is nonfixed and so are all its descendants. When a lower bound uses a regular subfamily of leading bases, also retain its reverse. One may form the actual family of paths on the union of the required parent sets, choosing continuations in pairs. A charged path with an earlier uncharged incumbent can use the earlier birth cap. In the first calculation of Part P one may choose the same original-group strategy in every group, and take every actual leading base in each retained shifted group. Extra actual paths can only add to an entering lower bound. The numerical estimates did not assume independent choices by mates.

### 3. The other exponents

For even $v$ and $j=0,1$ use the two programs of Part P. Odd $v$ and $j=2$ need only one layer. Use Part K (3) and Part L §2 and $Q=m/3$ for these cases. Write $r=g\bmod Q$. A base with a nonzero leading digit has at least $3-(H\bmod2)$ qualifying children. Here $g$ is even so $H\equiv1+r\bmod2$.

For odd $v$, $K=3L+1$, $g=L-2$, $z=\nu_3 L$, $Q=3^{z+1}$. If $z=0$, $r=0$ or $2$. If $z\ge1$, write $L/3^z\equiv w\bmod3$, $w=1,2$. Then the arities are $2$, followed by $z-1$ threes, then $w$. Use $z=1$ by the full-level insertion comparison. For even $v$ with $j=2$, $Q=9$, $r=2,5,8$. In all these small trees the same threshold works. For a direct check let $D_a$ count the product of the arities, $S_a$ the sum of the reciprocals of nonempty prefix products, and $n_0=3-(H\bmod2)$. With $V=m(.47-.16 S_a)$ it is enough that
$$
 D_a n_0\min(2V/3,.999V/(V+.999))\ge .16m .
$$
Follow a least-current edge at each split if total current is below threshold. The final base potential exceeds $V$, while its current is below $.16m/D_a$. The inequality contradicts this. The smallest example $m=9,r=0$ has $V=2.79$ and two qualifying children, which already give more than $1.47$ against $1.44$.

Thus every case supplies a set of active classes with center current $\theta\ge.16$ and a sufficient parity count in each. Initial continuation and final extension use the mass of the designated sign, down to depth $K^{o(1)}<b_*$. The margins in Part Q still hold. Both signs occur. In the paired case the active labels are in nonfixed pairs.

### 4. Spending the masses

Use the high-cycle lift of Part J §2. On each inactive center $R_*$-class place $|Z_r|$ literal changes of the indicated parity. Use reversed choices on mates for the paired version. A fixed class has net zero. These placements fit because
$$
             .471+.056<\log_3 2 .
$$
On every active class $u$ prescribe the two counts $B^\pm(u)$. Total masses of each parity are equal and at most $M$. In the ordinary test assign the remaining balanced pairs to one active class. In the paired test use reversal pairs in the fixed $R_*$-class, which is outside the active labels. The counts fit and have the required symmetry and margins.

For the literal substitutions repeat Part J §4 using the **whole center** as the prefix for interpolation. If $P$ is a dual polynomial of degree below $K$ with integral differences on the mains and one parity over each active class, the logarithm of translation bounds the cost of $P'$ there by $K^{o(1)}$. This follows since the selected depths are $K^{o(1)}$ and every progression has more than $K+2$ sites. By Part G (9) the nonconstant coefficients of $P$ in the center coordinate, after integration, have cost at most
$$
             (\rho-\theta)K+K^{o(1)}
                \ \le\ .47K+K^{o(1)} < b_*-1 .
$$
Two center arguments equal modulo $R_*$ have local coordinates equal modulo $3^{b_*-1}$. Hence their polynomial values differ integrally at three. The duality argument in Part J (6) now corrects all the inactive substitutions by changes on available progressions without changing their totals. Within each active class a lift may be moved to the actual parity progression by Newton interpolation. This gives exactly Part I (2).

Part Q §3 now applies. This gives the contradiction in each flag and proves the ternary test. The depth $.471K$ leaves a fixed margin over $.47K$. We make no optimality claim about the depth. The comparison may replace the supplied list.

### 5. Equality for the literal center

For the ordinary test in Part F at three suppose a literal choice passes with $b=M$ and no required word exists. Take the lift of Part F §4, with all center changes literal and the specified main totals, before imposing Part F (9). The lift exists by Part F (5). Its Taylor congruence gives cyclic divisibility on every projected cycle. At every center label its entries for $F=A-2H$ are the alternating sums less twice the signed count of the actual changes there. They are integers of the correct parity.

In the small valuation case of §1 choose $q=3^{2+\nu_3(\mu)}$ as there. Use the rule in Part J §3 directly on the center projections at $q/3,q$. The proof there needs the parity and divisibility of these sums, so its retained classes have the required current bounds. On a retained class take both actual counts. Their maximum is at least the absolute net, which meets Part J (5). On each inactive child the sum $S$ vanishes and the alternating sum is zero by parity. Hence the active nets sum to zero and include both signs. Leave every inactive change literal. The lift already passes Part I (2) after moving main support to the actual parity progressions by Newton interpolation. This proves sufficiency without any high cycle in this case.

In the remaining case use the second source of Part L §1 with the two actual parity counts. Apply §§2–3 and Parts M–Q exactly as above. Keep the actual exterior changes and the actual counts in all selected classes. Again there is no need to substitute new sites into the lift. The center budget is exhausted with the prescribed data, and Part I (2) holds. Part Q §3 supplies the sign conclusion. Thus the literal test too is exact, with the same ordinary and asymmetric answers.

## Part S. Short proofs of positive answers

### 1. How to obtain a short positive certificate

Use the noncritical reduction, Part B and Part E for all cases except the critical block with $3\nmid n$. The remaining order is $K=\lfloor\log_2 n\rfloor=2^{\nu_2(n)}-1$. Put $x=1-X$.

First allow the short certificate of Part A at the largest power of three $q_3\le4K$. Check an integral cycle with the required parity and cyclic divisibility and with negative reversal if prescribed, of absolute cost $C$ satisfying
$$
                       n>N+C+K^{10000008}.
$$
Acceptance follows by Part A Lemma 1, including exclusion of reflections in the ordinary test. The list needs only $O(K)$ entries with $O(K)$ bits under the cost bound. Use the successive antiderivatives of Part E §2.

Suppose this certificate is unavailable on a true input. By lifting the appropriate primary row from three in Part A (1b) a profile exists of cost $2D+O(K3^{K/6})$, where $D=3^{(K-1)/2}$. Thus $n\le N+3D$ for large $K$. With this window checked, allow Part C Theorem 2 if Part C (3) holds. Otherwise $3^{1+\nu_3(\mu)}\lceil\log_3(2K)\rceil^5>K$ eventually, by the failure of $3^{2+\nu_3(\mu)}\lceil\log_2 K\rceil^2\le K$. Take an actual solution, oriented by negation. Use the third source of masses in Part L §1. The comparisons at all examined levels still work. Any strictly cheaper comparison would produce the first certificate by Part K §8. For prescribed reflection use the paired argument in Part R §2.

Thus actual center changes supply a collection of distinct, disjoint ternary labels with a designated parity, with both signs present, in pairs for reflection. Their center current with the two main cells is at least $.16$. The number of initial paths is $K^{o(1)}$ since they are disjoint at their last common cycle period before the final extensions. All extended depths are $K^{o(1)}$. If the current of a marked label is $\lambda_i$, the actual count of its designated parity has
$$
               \log_3 h_i \ge \lambda_i K/2+K^{1-o(1)}
$$
by the strict cap margin as in Part Q. This is also true at the two main progressions with $h_i\ge D/4$. The geometric proof uses actual parity counts throughout, so the selected sites need not be recovered from any large cyclic witness.

The verifier takes any one of the alternatives with its own stated hypotheses. In particular unavailability of the first certificate is used only to prove completeness. No negative membership test is performed.

### 2. Certificate data on the remaining window

Check $3\nmid n$, the critical block and
$$
 D=3^{(K-1)/2},\qquad N\le n\le N+3D .
\tag{1}
$$
The alternating word has $U_i=(-1)^i$ and polynomial $U(X)$. Write
$$
 F=U-2H,\qquad H_i=(-1)^i b_i,\quad b_i\in\{0,1\}.
$$
The number of changes, meaning ones among the $b_i$, is $L=(n-N)/2$. At any odd modulus $q$ the sums of alternation on individual labels have absolute value at most one. Thus the vector $S$ of class sums of $F$ satisfies
$$
 \|S\|_1\le n-N+q,\qquad S=x^K G\bmod(X^q-1)
\tag{2}
$$
for integral $G$. On each cycle translate the labels by subtracting $(n-1)/2$ computed on it, so reversal is negation. The center consists of the labels over zero modulo three, referring throughout to the original sites $c\bmod3$.

At three the noncentral classes have odd size and the center even size. The entries are multiples of $D$. Using (2) at three, zero sum gives the only two possibilities
$$
 S=\pm D(0,1,-1).
\tag{3}
$$

Use the original indices. A cell $r$ means the progression $i=r+d_r j$ on the whole integer line, with $0\le r<d_r$ and $d_r=2\cdot3^{b_r}$. Start with the residues modulo six. Require as active one main progression at depth one over each noncentral primary residue, with the parity needing at least $(D-1)/2$ changes by (3). The main progressions have opposite parities.

Mark at most $K$ active center cells, of depths at most $\lfloor K^{1/4}\rfloor$, disjoint as ternary labels even on forgetting parity. Require both parities among them, and reflected pairs in the paired test. Compute the current on just these labels and the two mains as in Part G §2. Require
$$
          \theta\ge 4/25,\qquad
          h_i\ge3^{\lceil\lambda_i K/2\rceil+\lceil K^{1/3}\rceil}
$$
on the marked labels, with $\theta$ the total center current and $\lambda_i$ the current at label $i$. These rationals have polynomial bit size by elimination on a tree of polynomial size. The marks certify the stated conditions directly, without a record of how the cells were selected.

Put
$$
 s=\lceil\log_2 K\rceil,\quad b_{\max}=\lceil K/s\rceil,\quad
 B=\lceil K/4000\rceil .
$$
For each prime $\ell'\le B$ let $Q_{\ell'}$ be its largest power at most $B$. Partition the integers into at most $K^7$ cells by splitting progressions into three children at a time starting at depth one. Use depths through $b_{\max}$.

* A frozen cell lists at most $K^{30100}$ actual changes in its segment in $[0,n)$. An active cell specifies a count $h_r\ge K^{30000}$, at most its segment size. Check (3) from the counts and parities, and $L$ changes in total. Both main cells must be active with $h_r\ge D/4$ and opposite parities. All marked central cells must be active.
* Supply an integer Laurent polynomial $H$ on the full active progressions together with the actual frozen signed changes. The latter have coefficients $(-1)^i$. On active progressions allow $K^{12}$ terms altogether, indices of absolute value at most $2n$, indices and coefficients of at most $K^{20}$ bits in absolute value.
* In the paired test require the partition, the designated cells and the counts to match under $i\leftrightarrow n-1-i$, the frozen changes to be paired, and $H(X)=-X^{n-1}H(1/X)$.

For every active cell use $H_r^*=(-1)^r h_r$ and local variable $j$. Check
$$
 \begin{aligned}
 x^K&\mid U-2H,\qquad
 |H'(-1)+(n-1)L/2|\le nD/K^{1000},\\
 \sum_{i\in r} H_i&=H_r^*,\\
 \lvert\sum_{i\in r,\ j\equiv t\bmod Q_{\ell'}}H_i-H_r^*/Q_{\ell'}\rvert
 &\le h_r/K^{1000}\qquad(0\le t<Q_{\ell'}).
 \end{aligned}
\tag{4}
$$
Use all the indicated local powers. The first condition is checked by a truncated expansion at one using $U=(1-X^n)/(1+X)$ and binomial coefficients at signed indices. All checks use polynomial bit cost in $K$, including a bounded read of the certificate.

### 3. From an actual word to the certificate

Split the tree just enough to expose the marked cells. This starts with $O(K^{5/4})$ cells, since each step on a path adds two. Use the refinement, integral transfer and compression of Part C. Here are the details that change.

Put $\nu=\nu_3$. A bound $a$ on cost means valuation at least $-a$. We use rational polynomials $P$ of degree below $K$ with
$$
 d_r P(i)\quad\text{integral at three for every active }i\in r.
\tag{5}
$$
Integrality at three allows denominators prime to three. Let $e_r$ be the least nonnegative integer bounding the cost of the ordinary coefficients in $j$ of $d_r P(r+d_r j)$ for all these $P$. Call the two main cells and the marked cells required. Write $\rho=3(1-\theta)/4\le.63$. Our polynomial $P$ has values on the required cells of cost at most $\lfloor K^{1/4}\rfloor+1$, since the strides are twice powers of three. Integrality after clearing that factor extends from the designated parity progression to the whole ternary class by Newton interpolation. Apply Part G (9) on the required tree. The global coefficient cost, the cost on the full center and the coefficients in the required local coordinates respectively are at most
$$
 \rho K+O(K^{1/4}),\qquad
 (\rho-\theta)K+O(K^{1/4}),\qquad
 \lambda_i K/2+O(K^{1/4}).
$$
Multiplying by the stride preserves the last upper bound. These estimates hold with any additional active cells. On every required cell the actual count satisfies
$$
 h_r\ge K^{30000},\qquad h_r\ge K^{2000}3^{e_r}.
\tag{6}
$$
Indeed on the main cells $h_r\ge D/4$ and the weight is at most $1/2$. On each marked cell the $K^{1/3}$ in the exponent dominates the loss. All required counts and the depth restriction can be met by §1.

For the other cells apply Part C §6 to reach (6), freezing counts below $K^{30100}$ and splitting failures, with mates when necessary. We recall the bounds. At the final allowed depth all ordinary coefficients of $d_r P(r+d_r j)$ from degree $s$ up have nonnegative valuation by the global estimate above and $s b_{\max}\ge K$. The remaining integral-valued polynomial costs at most $\nu((s-1)!)$ by finite differences. Thus $3^{e_r}\le K^3$ there. For the number of splits, the module over the rationals integral at three generated by the weighted columns $d_r(1,i,\ldots,i^{K-1})^\top$ on active cells can only shrink. Its determinant valuation is at most $3K^2$ by one whole main progression. Between strict changes each failing cell must share its ternary residue at its own depth with a member of a final minimizing basis for that interval of operations. This is Part C (15), obtained by expanding the interpolation polynomials when the relevant residue has no basis site. Thus at most $2K$ failures at one depth, plus any required mates, and at most $K^7$ cells in total for large $K$. This count allows the initial cells above.

Start $H$ on the literal changes. By Part C Lemma 4 one can correct local totals at $Q_3$ on each active cell in steps of $3^{e_r+3\lceil\log_3 K\rceil}$, using (5) and (6) and keeping the Taylor condition. Pairing is by adding the negative reverse. Next, in the ordinary version the possible $R_0(-1)$ for active Laurent polynomials $R_0$ divisible by $x^{K-1}$ form a nonzero subgroup of the integers with positive generator $I$. By Part C §8, $I$ has no prime divisors except two and three and $\nu_2(I)\le K-1$, using the two main parities. A rational polynomial $P_0$ of degree at most $K-2$ satisfies
$$
 P_0(i)\equiv(-1)^i\bmod I\qquad (i\text{ active}).
$$
This is obtained by lifting the alternating functional modulo $I$ on the integer lattice of moment columns. Taking the finite logarithm of translation along each cell shows that $3^{\lceil\log_3 K\rceil}P_0'/I$ satisfies (5), since differences of $P_0/I$ along the cell are integral. Integrate between two selected sites of opposite parities over $c$ using the bound on the full center above. The difference of their values of $P_0/I$ is an integer plus $\pm2/I$. Hence
$$
 \nu_3(I)\le(\rho-\theta)K+O(K^{1/4}).
$$
Multiplication by $1-X^d$, $d=2\cdot3^{b_*}Q_3$ with $b_*$ the maximum active depth, permits a derivative adjustment in steps $dI$ without changing cell counts, local labels at three or Taylor data. Since $\rho-\theta\le.47<1/2$ and $b_*=o(K)$ this is $o(nD/K^{1000})$. In the paired test the derivative is automatic.

For the other primes and for compression use Part C §§9 and 11 unchanged. The two main progressions are of opposite parity, paired in the reflected application, with the same $D/4$ lower bound on their counts. No further condition over the center is used. This yields the data in §2.

### 4. Why the smaller local cutoff is sufficient

This is the additional numerical point needed for soundness. Keep the $K^{-10000}$ bound of Part C (27), obtained there from $h_r\ge K^{30000}$, with the proof of Part C Lemma 5 through Part C (32). For a surviving prime power $e$ the argument of Part C §14 already gives
$$
       \phi(e)\le K/300,\qquad
       9500\log K\le K\log p'/\phi(e)
$$
where $p'$ is its prime. The first inequality implies $p'\le e\le 2\phi(e)<K$. Substitution into the second gives
$$
                       e\le 2K/9500<K/4000 .
$$
Thus the preceding local Fourier representation only uses the new, smaller periods. No change of the active or frozen count thresholds is needed.

In Part C (34) use the global interpolation cost $.63K+o(K)$ at three. The binary estimates of Part C (35) stay unchanged. Summing the central binomial estimates over successive upper halves gives
$$
 \log_2\operatorname{lcm}(1,\ldots,B)\le2B+O(\log B),\qquad
 \log_2 U\le (.0005+o(1))K
$$
for the comparison stride of Part C (36). Indeed the prime powers in the upper half of the interval each contribute a prime factor to the central binomial coefficient, with at most the middle integer to handle for an odd endpoint. Using the ceiling of the half as next endpoint gives the stated sum. The two relevant strict inequalities are
$$
 1+.63\log_2 3 < 2(1-.0005),\qquad
 .63\log_2 3 < 1-.0005 .
$$
Both follow already from $3^{630}<2^{999}$. The first handles the second and all higher differences in Part C (38). For the first differences within a cell use the earlier binary cost $K/2+O(1)$ and no odd cost. The second displayed inequality then handles the final equal-parity slope comparison. This gives Part C (33), hence Part C (39). The construction of means and remaining realization proof in Part C §§12 and 17 apply unchanged, including exclusion of both reflections in the ordinary case. This proves soundness and Theorem 3 of the introduction.

## Part T. Splitting a zero parent

### 1. A local upper bound problem

Let $P=3^d$, $d\ge1$. Work over $D=\mathbb Z_{(3)}$. On the cycle $X^{3P}=1$, take
$$
 F=(1-X)^K G,\qquad G(1)\in D^\times,\qquad K\equiv P-2\bmod 2P,\quad K>0.
$$
Write $Y=X^3$ and $A(Y)=[F]_0$ for the part on exponents divisible by three, with the exponents divided by three. Require $A(1)=0$. A label $y\bmod P$ survives if, for every $n=1,3,\ldots,P$, the sum of coefficients of $A$ in its class modulo $n$ vanishes. We will bound the fraction of survivors in individual subtrees. There is no sign, symmetry, coefficient size or prescribed length constraint in this local calculation.

For $K=2^v-1$ these hypotheses on the order apply whenever $v$ is odd and $3^{d-1}\mid v$. Indeed $\nu_3(2^v+1)=1+\nu_3(v)$ by lifting, and the parity fixes the residue modulo $2P$. They apply to any selected primary class of sum zero, after a shift.

**Period reduction.** In this reduction let $p$ be odd, $Q=p^h$ and $M=\phi(Q)$. All first nonzero label profiles with unit quotient at one depend on $K$ only modulo $M$. Indeed, at order $d=p^j$, put
$$
      u_d=(1-\zeta_d)^{\phi(d)}/p,\qquad
      \epsilon_d=u_d^{Q/d}.
$$
The valuation of $u_d+1$ is at least $1/(p-1)$. Write $r=d/p$, replace $(1-\zeta_d)^r$ by $1-\zeta_p$ modulo $p$, and use $\prod_{i=1}^{p-1}(1-\zeta_p^i)=p$ with $(p-1)!\equiv-1\bmod p$. The replacement after division by $1-\zeta_p$ has error of valuation at least $1-1/(p-1)$. Raising to each further power $p$ increases the bound for closeness to $-1$ by at least one.

Starting at $U=-1$, correct successively at $j=1,\ldots,h$ by adding a multiple of $p^{h-j}(X^{p^{j-1}}-1)$ over $\mathbb Z_{(p)}[X]$. Earlier corrections all have valuation at least $h-j+1$, so the residual $\epsilon_d-U(\zeta_d)$ has valuation at least $h-j+1/(p-1)$. The local cyclotomic integer ring is a discrete valuation ring with parameter $1-\zeta_d$ by the shifted Eisenstein polynomial. This gives the required correction. The resulting $U$ is a unit on the cycle since $U(1)=-1$ and the group ring modulo $p$ is local. For the two polynomials
$$
 (1-X)^{K+M}G,\qquad (1-X)^K UG
$$
the first has each primitive component of order $d$ equal to $p^{Q/d}$ times the second's. At any parent of zero sum the child entries come solely from this new component. Hence the locations of all first nonzero entries agree, and the same argument applies to the inverse map. The larger coefficients have changed. This does not preserve unscaled cost or parity. Here first nonzero locations in the $X$ tree restrict to precisely those in the chosen primary class, since its sum vanishes. We can therefore reduce to $K=P-2$.

### 2. A single multiplier for all primitive parts

Set $x=1-X$ and $V=1-Y$. We use a related interpolation. There is a cyclic unit $W$ with $W(1)=1$ such that at every primitive root of order $3r$, for $r=3^j$, $0\le j\le d$,
$$
 W=\left(\frac{x^r}{1-X^r}\right)^{P/r}.
$$
Indeed at $r=1$ the value is one. At each larger $r$ the ratio before exponentiation is within valuation $1/2$ or better of one, by the binomial identity modulo three and $\nu_3(1-X^r)=1/2$. Cubing raises that bound by at least one. Start with one, and correct in increasing $j$ by a multiple of $3^{d-j}(X^r-1)$, which vanishes on all previous roots. Earlier corrections have valuation at least $d-j+1$ at the new root. Thus the remaining error, of valuation at least $d-j+1/2$, admits the required division in $D[\zeta_{3r}]$, a discrete valuation ring by shifted Eisenstein. A polynomial representative gives the correction at all conjugates. The result is a unit because the cycle has prime-power length and the augmentation is a unit.

Replace $G$ by $\tilde G=WG$, write $\tilde G=\sum_{i=0}^2 X^i G_i(Y)$ and scale to $\tilde G(1)=1$. On the three-cycle $x^{P-2}$ is proportional to $x$ since $(P-3)/2$ is a multiple of three and $x^2=-3X$ at primitive cube roots. Consequently $A(1)=0$ says $G_0(1)=G_2(1)$. Now
$$
 H=[(1+X+X^2)^2\tilde G]_0
 =(1+2Y)G_0+3YG_1+(2Y+Y^2)G_2
 =3+3bV+V^2 R(Y).
$$
The linear coefficient is a multiple of three by that equality. Take ordinary polynomial representatives throughout. Conversely, for any $b\in D$ and any $R\in D[Y]$ one can take
$$
 \tilde G=X(1+(1+b)V)+(1-X)V(R+3(1+b)).
$$
The two equalities at one and the formula for $H$ follow by multiplication. Thus all the terminal coefficients of $R$ are freely assignable, even with $b=0$.

### 3. Splitting a zero parent

At a primitive $Y$-root of order $3n$, $n=1,3,\ldots,P/3$, all three roots above it have order $9n$. Set $Z=Y^n$, $m=P/(3n)$ and $h=(m-1)/2$. Projection onto the $X$-exponents divisible by three is averaging on the three roots above $Y$. By §2 and $(1-Z)^2=-3Z$ at this root,
$$
 A=(-3)^h Z^h (1-Z)H/V^2.
$$
Except on the last level $h\equiv1\bmod3$. On the last level $h=0$. Suppress the scalar $(-3)^h$ and the final rotation by $Z^{-1}$, which only permutes the last children. A zero-sum representative of this new primitive component on the $3n$-cycle is
$$
 (1-Z)\big[ZR-(L_n^2+b L_n(1-Z))\big],\qquad L_n=(1-Z)/V.
$$
This follows by replacing $3$ by $-Z^{-1}(1-Z)^2$ in $H$. The missing lower components put a common entry on the three children of each parent. This entry is one third of that parent sum and vanishes on every surviving parent.

Write $R_s$ for the sum of the coefficients of $R$ in class $s\bmod n$, $0\le s<n$, and write $R_i'$ for the child totals in classes $s+in\bmod 3n$, $0\le i<3$. Thus $\sum R_i'=R_s$. Put $p=s+1+b$. The three coefficients of $L_n^2+bL_n(1-Z)$ here are $p,n-p,0$. The three entries that determine survival, up to the scalar and final rotation, are
$$
 R_2'-R_1'-p,\quad R_0'-R_2'-n+2p,\quad R_1'-R_0'+n-p.
$$
They sum to zero. There are two useful actions.

* All survive exactly when $R_s\equiv n\bmod3$ and the child totals are
$$
 (a_0+n-p,a_0,a_0+p),\qquad a_0=(R_s-n)/3.
$$
* One specified child can always be kept, with any desired value of its own $R_i'$. For normalized entry $i$ and its corresponding $R_i'$ the sum and difference equations on the other two have determinant of absolute value two. On the final level the rotation by $Z^{-1}$ sends normalized entry $i+1$ to physical child $i$, with indices modulo three. If prescribing that physical child's own $R_i'$, entry $i+1$ fixes another total by one difference and the sum fixes the third, with determinant of absolute value one. Both determinants are units at three. No further split follows the rotation. It preserves the number of survivors under each parent. Additional zeros can only help.

Any assigned totals on a discarded branch can be completed freely. Conversely every actual split keeps three, one or zero. Hence the best attainable value is exactly the maximum over these actions. In particular no independence of actual signs or of the whole coefficient vector $A$ has been assumed.

### 4. Invariant

At width $n=3^j$ set
$$
 z=2p-n,\qquad I=8nR_s-3z^2+n^2 .
$$
The three child coordinates $z_i=z+2(i-1)n$ are the three lifts of $z\bmod n$. At any fixed level these coordinates run bijectively through its residue classes, for any $b$. Direct substitution from §3 proves that each all-surviving split passes the **same** $I$ to all three children. The condition $R_s\equiv n\bmod3$ is exactly $I+3z^2\equiv0\bmod3n$.

After a full root split put $I=-3a$. At the root any $a\in D$ can be chosen, since $8$ is a unit. At every width $n\ge3$ the same parameter exists and has
$$
 a\equiv z^2\bmod(n/3),\qquad
 \text{all three can survive}\ \Longleftrightarrow\ a\equiv z^2\bmod n.
$$
Keeping a single child allows **any** new $a$ there with the inherited congruence modulo $n$, by freedom of its $R_i'$. These descriptions are independent of representatives. At the root the best one-child option is dominated by keeping three with the desired child's parameter. Thus a single congruence and the reset are sufficient. In particular $b=0$ suffices for the maximum.

### 5. Off the central path

Consider a residue $z\ne0\bmod3^j$ with $s=\nu_3(z)<j$, with $h$ further splits. The state variable is
$$
 r=\min(s,\nu_3(a-z^2)-j)\in\{-1,0,\ldots,s\},
$$
using $\nu_3(0)=\infty$. A full split at $0\le r<s$ gives three children in state $r-1$. At $r=s$ it gives one in $s$ and two in $s-1$. Indeed the differences between the three squares have valuation exactly $j+s$ with three distinct digits after division at that place. A single child can always be reset to $s$.

Let $T_{s,r}(h)$ be the optimum and $M_s(h)$ the optimum with parameter free. All values at $h=0$ are one. The full split is optimal whenever available. To see this inductively, the bad state at $h>0$ has value $M_s(h-1)$ and every state can get at least that value. Each of three full-split children can therefore get at least $M_s(h-2)$ when $h\ge2$, and $M_s(h-1)\le3M_s(h-2)$ by truncation. For $h=1$ it is immediate. The recurrences preserve monotonicity in $r$, so the free maximum is attained in state $s$. They give
$$
 \begin{aligned}
 M_s(h)&=3^h &&(0\le h\le s+1),\\
 M_s(h)&=M_s(h-1)+2\cdot3^s M_s(h-s-2) &&(h\ge s+2),\\
 T_{s,r}(h)&=
 \begin{cases}
 3^h & h\le r+1,\\
 3^{r+1}M_s(h-r-2)&h>r+1
 \end{cases}
 &&(-1\le r<s).
 \end{aligned}
$$
In particular $T_{s,s-1}(h)\ge M_s(h)/3$ by truncation.

### 6. The central side states

At $z=0\bmod3^j$ with parameter $a$, a full split requires $\nu_3(a)\ge j$. Its central child, if still needed, has the same parameter. Both other children have state
$$
                 r=\min(j,\nu_3(a-3^{2j})-j-1)
$$
in the notation of §5, since their coordinates are $\pm3^j$ modulo $3^{j+1}$. These rules suffice for the estimates in Part U. At $j=0$ a full split is allowed with freely chosen $a$ and the same formula applies.

## Part U. Shorter cycles for odd valuations

### 1. Statement

Let $v=\nu_2(n)$ be sufficiently large and odd. Put $K=2^v-1$, $N=2^K$, and assume $N\le n<2N$ and $3\nmid n$. Use
$$
 d=1+\nu_3(v)\ge5,\quad j=\lfloor (d-5)/2\rfloor,\quad
 b=j+1,\quad q=3^b,\quad H=\lceil K/q\rceil,\quad Q=3^H .
$$
For each label $r\bmod Q$ write $A_r=\sum_{0\le i<n,\ i\equiv r\bmod Q}(-1)^i$.

**Theorem 1.** An order-$K$ sign word of length $n$ exists if and only if there are integers $S_r$ on this cycle with
$$
 S\in(1-X)^K\mathbb Z[X]/(X^Q-1),\qquad S_r\equiv A_r\bmod2,\qquad
                  \sum_r |S_r-A_r|\le n-N.                            \tag{1}
$$
For negative reversal require $S_r=-S_{n-1-r}$. Use the unrestricted test also for forbidding both reflections. Every solution has exact order $K$. A successful list need not itself be realized.

The depth is $O(K/\sqrt{3^{\nu_3(v)}})$, hence $o(K)$ as $\nu_3(v)\to\infty$ in the odd family, with bit cost $2^{O(K^2/3^{\nu_3(v)})}$. For example take $v=3^a$ and let $a$ grow. This uses the depth-explicit algorithm of Part J §1 with Part H. No polynomial search bound is inferred. The improvement concerns a subset of exponents for which the length-digit test of Part J can still be used separately when faster.

### 2. Every coarse class has enough coverage

Call a label covered if its own sum or an ancestor sum is nonzero. We use Part T §§3–6. In a center class of relative depth $j$, the **covered fraction is at least $16/27$** by relative depth $2j+5$, hence also at depth $d$. Here and below relative depth starts at the primary center. A previously covered class already satisfies this. For the other classes the following proof bounds the possible fraction surviving after the remaining splits.

Write $m_s(h)=M_s(h)/3^h$. For $h\ge s+1$ the recurrence gives
$$
                  m_s(h)\le 1/3+(2/3)3^{-(h-s-1)}
$$
by starting with one and using $m_s(h)\le m_s(h-1)/3+2/9$. Also a side state $r<s$ with $h>r+1$ has surviving fraction at most $1/3$, by the forced one-child step. This proves the claimed bound for any noncentral class at depth $j$, since $s<j$ and $h=j+5$.

For a central class at depth $k$ call its two noncentral children high if their state is $k$. This requires $\nu_3(a)=2k$ and leading digit one, by the square test. Otherwise they are low, with state at most $k-1$. A single-child choice always gives at most $1/3$ of the leaves of a class. We may therefore consider full splits whenever an upper bound is at least $1/3$.

* At depth $k$ with $k+3$ splits left the central fraction is at most $5/9$. Low sides each have at most $1/3$ and the remaining child at most one. High sides each have at most $5/9$ by $m_k(k+2)$. In this case the remaining child has at most $5/9$ too. Indeed its parameter has valuation $2k$, so if it keeps three children both sides there are low with state at most $k-2$ and $k+1$ splits left. A one-child choice only lowers the bound.
* At depth $j$ with $j+5$ splits left low sides each have at most $1/3$, and the center child has at most $5/9$ by the preceding case. This gives $11/27$. If the sides are high each has at most $29/81$ by $m_j(j+4)$. On the central path at depths $j+1$ and $j+2$ all full splits have low sides, since the parameter still has valuation $2j$. Each such side with parent at $j+i$, $i=1,2$, has state at most $j-i-1$, with $j+4-i$ splits left. Thus each has at most $1/3$. Even allowing one for the entire center after these two splits gives at most $11/27$ for the center child. If either split is unavailable or omitted the same upper bound holds. The combined fraction is at most $(2\cdot29/81+11/27)/3<11/27$.

When the displayed upper bound for a side state would be below $-1$, that full split is unavailable. This includes the small-depth boundary cases. The proof bounds all assignments including ones which voluntarily discard branches.

### 3. A current bound that allows separate extensions

Take both main primaries. In the center take as terminals all **first** nonzero classes down to absolute depth $d+1$. They are disjoint. Give each terminal at absolute depth $t$ a reference weight $w_i=3^{-t}$. A terminal carries resistance $1/2$ to ground, each tree edge resistance one. Inject unit current at the root, using the notation $\rho$, $\lambda_i$, $\pi_y$, $\theta$ of Part I for root potential, terminal current, vertex potential and total center current. A full ternary subtree at any depth has resistance $1/2$.

Temporarily refine an early terminal above depth $b$ completely to depth $b$, without changing the resistance. Treat the two mains this way as well. In each class $y$ at depth $b$, the reference weight of all terminals below it, counting $y$ itself if applicable, is at least $(16/27)/q$ by §2. Thus the tree is full down to this depth. For each original center terminal of depth at least $b$, extend by one unary edge whenever its current exceeds
$$
                              (23/8)w_i.                           \tag{2}
$$
The reference weight stays fixed. Recompute currents after extension. Do this on mates together when paired. All extensions terminate after $O(1/w_i)$ steps per terminal because $\rho\le3/4$ from the mains alone. The maximum absolute depth is now $O(3^{d+1}+d)=O(v)=O(\log K)$.

Every extended terminal finally has current greater than $(69/40)w_i$. Indeed potentials at the original parent nodes never decrease. The root resistance can only increase, and the ratio of a child potential to its parent's is $R/(1+R)$ with $R$ its subtree resistance. Just before the last extension the resistance measured from the original parent along this path was at least $3/2$. Adding one retains at least $3/5$ of its current at the same potential, and later changes can only increase that parent potential. Multiply by $23/8$.

**Bound at every vertex of depth $b$.** Put $w=1/q$. At any $y$ of depth $b$ with incoming current at most $w$, send a trial amount $w$ to its terminals in proportion to their reference weights. Each trial terminal current is at most $(27/16)w_i$. Some path from $y$ to an original terminal has actual current at most trial on every edge, by repeated addition. Its terminal cannot have been extended, since $69/40>27/16$. Summing the drops on this path and including the last resistance $1/2$ gives
$$
                  \pi_y\le (27/16)w/2=27w/32.
$$
Indeed at distance $l$ the trial current is at most $(27/16)w3^{-l}$ and the remaining half times the terminal bound completes the geometric sum. This also covers a path of length zero.

On the full tree through depth $b$ subtract the reference potential $3^{-t}/2$ at depth $t$. The difference is harmonic in its interior including the root, since the injected currents are equal. A maximum occurs at a boundary vertex $y$ at depth $b$. Its parent difference is no larger, so the current to $y$ is at most $w$. The preceding bound therefore gives
$$
 \begin{gathered}
 \pi_y\le27/(32q)\quad\text{for every }y\text{ at depth }b,\\
 \rho\le1/2+11/(32q),\qquad \theta=1-4\rho/3\ge 1/3-11/(24q)>.16.
 \end{gathered}
                                                                    \tag{3}
$$
At a virtual terminal of depth $b$ the current is twice its potential. Summing these bounds shows that any early center terminal carries at most $(27/16)w_i$. Undo all temporary refinements. Thus the cap (2) holds for every original center terminal, using its current at the end of its possible extension. The voltage bound at depth $b$ is needed only in classes with inactive labels, where there was no temporary refinement.

### 4. Paying for the active labels

Necessity of (1) follows as in Part J §1. For sufficiency use Part J §2, which uses no digit restriction. Restrict to the small window there and use the oriented primary row $D(0,1,-1)$ or its negative starting at $c=(n-1)/2\bmod3$, with $D=3^{(K-1)/2}$. The quotient of the lift of $S$ in (1) is a unit at one over $\mathbb Z_{(3)}$. Indeed at a primitive cube root the row has valuation $(K-1)/2+1/2=K/2$. Divide by $(1-X)^K$ there and reduce at $X=1$ modulo three. Shifting the center to zero preserves this condition. The full low cycle of depth $d+1$ divides $Q$, so §2 applies.

Use $Z_r=(A_r-S_r)/2$ on the $Q$-cycle. Use the main totals, main costs and budget $M\le3^{.18K}$ per parity on the center from Part J §2. The projected center net is zero and its variation at depth $H$ is at most $2M$. Write $B^+(u),B^-(u)$ for the sums below a class $u$ of the positive and negative parts of $Z$. At each first nonzero class of depth $t$ at least one of these is at least
$$
 \tfrac12\left(3^{\lfloor(K-3^{t-1})/(2\cdot3^{t-1})\rfloor}-1\right).
$$
Indeed the alternating sum has magnitude at most one. For the divisibility of $S$ used here, give $1-X$ weight one and 3 weight $2\cdot3^{t-1}$. On the $3^t$-cycle reducing the $3^t$-th power of $1-X$ does not lower weight, by $\nu_3\binom{3^t}{i}=t-\nu_3(i)$ for $0<i<3^t$. The resulting coefficients have valuation at least $\lceil(K-3^t+1)/(2\cdot3^{t-1})\rceil$, the exponent displayed. Both signs occur among the first contributions. Their projected $S$ sums add to zero since the uncovered labels all have zero sum. The sign of $Z$ after projection is opposite to the sign of that first contribution.

Use that designated parity for each terminal. Each extension in §3 goes to a child of largest mass of that parity, losing at most a factor three. For paired data all first nonzero classes are nonfixed. Their descendants cannot be fixed and the choices can be mirrored. Both parities are still present. The extended labels now satisfy
$$
 \log_3\max(B^+,B^-)\ge (3/2)K w_i-O(v),\qquad
                 \lambda_i K/2\le(23/16)K w_i.
$$
Here $w_i\ge3^{-d-1}\ge1/(9v)$, and each extension remains at depth $O(v)\ll H$. The gap dominates $1000A_*$ of Part I (1) uniformly. Along with (3), this verifies all current and count margins.

### 5. Literal substitutions and completion

Keep both counts on each resulting active class. On other center $Q$-labels spend $|Z_r|$ literal changes of the indicated sign. The total used in each parity is the sum of its masses over the center, at most $M$, and the two totals agree. Spend any remaining balanced pairs on one active class in the ordinary case. In the paired case use literal reversal pairs on the fixed $Q$-label, which is outside the active labels and has zero net. Match all other counts and placements by reversal. All placements fit because $1/3+.18<\log_3 2$ and $H\le K/3+1$.

Use the lift of Part J §2. The moment error from any replacement within one inactive $Q$-class belongs to the difference module on the mains and one majority parity per active class. To see this repeat Part J §4 using its containing vertex $y$ of depth $b$, which exists by §3. Every inactive class has such a prefix in the actual active tree. For a dual polynomial of degree below $K$, the logarithm of translation gives derivative cost $O(v)$ on all available classes. Interpolation by Part G (9) in the full class $y$, then integration, gives nonconstant coefficient cost at most
$$
                  K\pi_y+O(v)\le 27K/(32q)+O(v)< H-b
$$
in the local coordinate at $y$. The last margin holds since $q\le 9v$. Two representatives of the same $Q$-class agree modulo $3^{H-b}$ in this coordinate. The duality argument of Part J (6) therefore gives the required inclusion. Subtract a representative column on each inactive class to apply it, since the net there is fixed. Move coefficients within available classes onto their actual progressions by Newton interpolation. This gives Part I (2) and completes the proof for all three flags.

## Part V. Shorter cycles from order congruences

### 1. Orders congruent to a negative integer

Let $p$ be an odd prime, $\nu=\nu_p$, $D=\mathbb Z_{(p)}$, $P=p^d$, $K\ge1$, and take a positive integer $e$ with
$$
                       K+e=cP .
$$
Let $F=(1-X)^K G$ with $G\in D[X]$, $G(1)$ a unit. On the $pP$ cycle consider the primary class $0\bmod p$. As usual let $A(Y)=[F]_0$ be its projection in $Y=X^p$. Allow an arbitrary prior shift to select this class. Let $s\bmod p^j$, $0\le j<d$, be any class in $Y$. Count a descendant modulo $P$ as covered if any sum from $s$ through the descendant is nonzero. Put
$$
             a=e-1-\nu(e!),\qquad \Delta=d-a-ej.
$$
Assume $\Delta>0$. If $f$ is the fraction of descendants for which **every split on their path from $s$ has all $p$ children zero**, then for $f>0$
$$
   \frac{\Delta}{e}\le
         \sum_{l\ge1}\min(1,p^{-l}/f).                              \tag{1}
$$
In particular the covered fraction is at least $(2/p)(1-f)$. Indeed at the first split that fails to have all children zero, either the parent was already covered or at least two children are nonzero since their sum is zero. Such first failures partition the complement of the full paths into subtrees.

Consequently, in **every** class of this depth the following fractions are covered.
$$
\begin{array}{c|c|c|c}
 p&\Delta/e\text{ at least}& f\text{ at most}&\text{coverage at least}\\\hline
 3&5/2&1/9&16/27\\
 5&9/5&1/16&3/8
\end{array}                                                        \tag{2}
$$
The sum on the right in (1) is strictly decreasing, with the displayed values at $1/9$ and $1/16$. At three with $e=2$, Part U improves the required $d$ from $2j+6$ to $2j+5$.

### 2. Passing from one order to the whole tree

As in Part T §2, choose a single unit $W$ on the $pP$ cycle, $W(1)=1$, equal at each primitive root of order $pr$, $r=p^i$, $0\le i\le d$, to
$$
                     \left(\frac{(1-X)^r}{1-X^r}\right)^{P/r}.
$$
The valuation of the ratio minus one before raising to $P/r$ is at least $1-1/(p-1)\ge1/(p-1)$ by the binomial theorem. Each powering by $p$ improves this by at least one. Starting with one, correct at successive levels by a multiple of $p^{d-i}(X^r-1)$, which does not change the earlier values. Earlier corrections have valuation at least $d-i+1$ at the new level. The required quotient is in $D[\zeta_{pr}]$ by shifted Eisenstein, giving the polynomial correction. Choose any representative.

Expand
$$
       W^cG=\sum_{i=0}^{e-1}g_i(1-X)^i+(1-X)^eJ,\qquad
       g_0=G(1).
$$
The rational function obtained by projecting $W^cG/(1-X)^e$ onto the primary center has expansion at zero
$$
 R(Y)+\sum_{y\ge0} L(y)Y^y,\qquad
 R=[J]_0,\qquad
 L(y)=\sum_{i=0}^{e-1}g_i\binom{py+e-1-i}{e-1-i}.                    \tag{3}
$$
Thus $L$ has degree $e-1$ with leading coefficient $g_0 p^{e-1}/(e-1)!$. At a primitive $Y$-root of order $r=pn$, the fraction from (3) multiplied by $(1-Y^n)^{cP/r}$ gives $A(Y)$. Indeed each of the $p$ roots above it has order $pr$, so this is the same factor on all the roots before averaging. Evaluations use the rational continuation, with no convergence assumption at roots.

### 3. A distribution with a polynomial part

For $n\mid P$ let $R_n(t)$ denote the sum in class $t\bmod n$, with least representative $t$. Write $L(y)=\sum_i l_i y^i$. Define the polynomial $B_n$ by
$$
 \frac{B_n(t)}n=\operatorname{CT}_{z=0}
             L(\partial_z)\frac{e^{tz}}{1-e^{nz}}
 =-\sum_{i=0}^{e-1} l_i\,\frac{n^i}{i+1}
                   \mathcal B_{i+1}(t/n),                            \tag{4}
$$
where $\mathcal B_m(x)$ is the monic Bernoulli polynomial defined by $u e^{xu}/(e^u-1)=\sum_m\mathcal B_m(x)u^m/m!$. The formula follows by differentiation of the formal Laurent series. Thus $B_n$ has degree $e$ with leading coefficient $-g_0 p^{e-1}/e!$, independent of $n$.

Set $D_n(t)=R_n(t)+B_n(t)/n$. These lists add exactly under folding, by summing the geometric expressions on the right of the constant-term operation before differentiation. For every nontrivial $n$-th root $\zeta$, $\sum_t D_n(t)\zeta^t$ equals (3) at $\zeta$. Indeed summing the geometric fractions with those weights gives $1/(1-\zeta e^z)$, regular at zero.

For $r=pn$ the part of the $r$-fold of $A$ left after subtracting the common parent mean from each sibling list is therefore exactly
$$
                         (1-Y^n)^{cP/r}D_r
$$
on the $r$ cycle. Both sides agree on primitive roots by §2 and vanish on the lower roots. Multiplication here acts within each sibling list of length $p$, with kernel just the constants, since on the nonconstant characters the eigenvalues are nonzero. Thus all-zero children force equal $D_r$ entries there. Along each path consisting only of such splits, $nD_n(t)$ stays constant.

In particular for the terminal labels $u=s+p^j x$ on these paths,
$$
 B_P(s+p^j x)-p^j D_{p^j}(s)=-P R_P(s+p^j x)\in P D .               \tag{5}
$$
The constant term on the left need not be integral separately. The leading coefficient of this degree-$e$ polynomial in $x$ has valuation $a+ej$.

### 4. Counting with the roots

If $f>0$ take $x$ uniformly from the successful least representatives modulo $p^{d-j}$. Factor the polynomial in (5) over an algebraic closure of $\mathbb Q_p$, listing all $e$ roots with multiplicity. For each such $x$, the sum of the valuations of its distances to the roots is at least $\Delta$. We can replace each valuation by its positive part truncated at $\Delta$ and keep this lower bound, including at a root. Since $p$ is odd, $a\ge0$ and $\Delta\le d-j$.

For a fixed root $\alpha$ and $1\le l\le\Delta$, the integers $x$ with $\nu(x-\alpha)>l-1$ lie in a single class modulo $p^l$, by the ultrametric inequality and the integral valuation of nonzero integer differences. Their conditional probability is at most $\min(1,p^{-l}/f)$. Summing these probabilities bounds the expected truncated positive part from above, also for fractional valuations. This proves (1).

### 5. Application to the binary decision

Use $v,K,N,n$ and the three flags of Part U §1, now allowing either parity of $v$, and $15\nmid n$. Use $p=3$ if $3\nmid n$ and $p=5$ otherwise. Suppose
$$
 p^d\mid K+e,\qquad p^d\le pv,\qquad
 j=\left\lfloor \frac{d-a}{e}-\tau_p\right\rfloor,\quad
          \tau_3=5/2,\quad \tau_5=9/5,
$$
where $e$ is any positive integer, $a=e-1-\nu_p(e!)$. Require $j\ge0$ at three and $j\ge1$ at five. Put $b=j+1$, $q=p^b$, $H=\lceil K/q\rceil$ and $Q=p^H$.

**Theorem 1.** For sufficiently large $v$, the test Part U (1) with this $Q$ is equivalent to existence of the requested word. It covers each symmetry flag, at order $K$, independently of the remaining digits of $n$. The bit cost is $2^{O((K/q)^2)}$. In particular for fixed $e$ the depth is $O_e(K/p^{d/e})$. For either prime use, for example, $e=2$ and $v=(p-1)p^u/2$ with $u$ growing. Lifting gives $d=u+1$. The test only improves on the general asymptotic depth where the indicated $q$ is sufficiently large.

By Part C §2 the primary rows at five can be listed explicitly. Necessity and reduction to the small window are as in Part J. For weight eight at five in the two unrestricted tests a pass already implies $n\ge N+8D_0$, where $D_0=5^{(K+1)/4-1}$, by divisibility by eight as in Part J. That case has the direct sign conclusion of Part F. In all remaining cases we have exactly the oriented zero-center rows of Part I. At five the third binomial sums of the three displayed zero-center rows in Part I §1 after scaling down are $7,13,1$ in the given orientations. Indeed the only terms are $f_3+4f_4$, giving $-1+4\cdot2$, $1+4\cdot3$ and $-3+4\cdot1$. Negation changes their sign. The lower sums vanish modulo five. Thus the valuation at the primitive fifth root is $K/4$ before scaling down, giving a unit quotient at one. At three this was checked in Part U. Equation (2) applies with $A$ there taken as the primary projection of the sign list $S$, after shifting. The low period $pP$ divides $Q$ for large $v$.

Here are the changes in the current calculation of Part U §3. Write $\eta$ for the last column of (2). Take the $p-1$ mains and all first nonzero center classes through absolute depth $d+1$. Reference weights are $w_i=p^{-t_i}$ at their original depths $t_i$. Early terminals and mains can again be temporarily refined down to depth $b$, and each vertex there sees terminal weight at least $\eta/q$. The terminal resistance is $1/(p-1)$. Extend eligible paths singly or in reflected pairs until
$$
                    \lambda_i\le (39/40)p\,w_i .
$$
Each extended path retains final current strictly greater than
$$
            \frac{p}{2p-1}\frac{39p}{40}w_i>\frac{w_i}{\eta},
$$
using the minimum resistance $1+1/(p-1)$ from the original parent before the last extension. These inequalities hold for each row in (2). The extensions stop at depths $O(p^{d+1})=O(v)$, using the mains alone to bound $\rho\le p/(p-1)^2$.

At any depth-$b$ vertex of incoming current at most $1/q$, compare with the proportional flow of $1/q$. Following a path below or equal to trial, as in Part U, leads to an unextended terminal. Hence the vertex potential is at most $1/((p-1)\eta q)$. By the same harmonic maximum argument subtracting $p^{-t}/(p-1)$ at depth $t$, this holds at every depth-$b$ vertex, and
$$
 \rho\le\frac1{p-1}+\frac{1/\eta-1}{(p-1)q},\qquad
 \theta\ge\frac1p-\frac{p-1}{p q}(1/\eta-1).
$$
Thus $\theta>.16$ at three and $\theta>.05$ at five using the required minimum $q$ in each case. Early terminal currents are at most $w_i/\eta$ by summing the bounds on the temporary refinement.

The parity masses after extension satisfy
$$
       \log_p \max(B_i^+,B_i^-)\ge \frac p{p-1}K w_i-O(v),
       \qquad
       \lambda_i K/(p-1)\le \frac{39p}{40(p-1)}K w_i.
$$
This uses Part C (7) for the first nonzero sum with $w_i\ge1/(p^2v)$ and loses at most one base-$p$ digit per extension by always taking a largest child of the specified parity. The gap suffices for Part I uniformly. Literal placements and all budget and pairing conditions are as in Part U §§4–5. At five use $1/25+.06<\log_5 2$ for the capacity. For the substitution at an inactive label use
$$
           K\pi_y+O(v)\le K/((p-1)\eta q)+O(v)<H-b .
$$
The two constants $1/((p-1)\eta)$ are $27/32$ and $2/3$. Thus the interpolation and lift of Part U §5 apply, and Part I gives existence. The bit estimate again uses Part J §1.

## Checks, questions and references

### What the computation establishes

The [versioned source](https://github.com/alext512/littlewood-polynomials/tree/v1.8.0/papers/binary-range) includes standard-library Python programs and the complete arithmetic transcripts. From the paper directory run `python -I -B verify.py` with assertions enabled. Section and equation numbers restart in each part. The programs use the following conventions.

**The finite proof.** Run `checks/check.py` and `checks/repeat.py` with argument 9. Both use a grid of 71 knots and integer scale $10^{11}$. Part P proves that these computations bound all admissible heights. At depths one through five the first program passes respectively 87, 39, 50, 43 and 44 of the classes then under consideration. A pass at depth $i$ accounts for $3^{5-i}$ final classes. This covers 8723 of 8748 and leaves the 25 in Part P §2. The second program checks the remaining families by 136 allocations. All give strictly positive margins. For the other exponents `checks/easy.py` checks the seven one-layer cases of Part R §3 by rational arithmetic.

**Supplementary checks.** The programs below test examples and components of the proof. Their finite ranges provide no numerical onset for Theorem 1.

* `checks/examples.py` enumerates all sign words of length twelve, checks offsets in Part B through $v=24$, enumerates the primary rows, reproduces the matrix calculation at $k=163$, tests the two starting coefficients in Part K and checks the child indexing and invariant of Part T.
* `checks/poles.py` compares the coefficient identity of Part V against direct binomial expansions for 589 cases with 42578 parent comparisons at three, five and seven. At seven these checks concern only the local identity. The sign conclusion here uses three and five.
* `checks/concentration.py` with argument 120 checks 1344 polynomial examples and 480 trees at three and five. It uses exact resistances and fixed pseudorandom seeds.

The verification here consists of written mathematics and finite calculation. No full Lean verification is claimed.

### Open questions

Can the starting length be made effective? Is the necessary cycle depth smaller in general, particularly in the ternary equality case? Can one find a positive certificate in polynomial time, or verify absence with a short certificate? Beyond the binary logarithmic range, which of the extra moment conditions in Papers VI and VIII admit comparably short tests? Even an effective theorem in the present range would leave order thirteen at length 480 outside it.

### References and attribution

* D. W. Boyd. [On a problem of Byrnes concerning polynomials with restricted coefficients](https://doi.org/10.1090/S0025-5718-97-00892-2). Mathematics of Computation 66 (1997), 1697–1703.
* J. Buhler, S. Golan, R. Pratt and S. Wagon. [Littlewood polynomials, spectral-null codes, and equipowerful partitions](https://arxiv.org/abs/1912.03491).
* S. Wagon, D. Reeves, Claude, Astra and contributors. [Equipow](https://github.com/dreeves/equipow/blob/96b77700661b9cbd0c0004727cd2d018a6bf823c/index.html). The introduction links to the specific comparisons used here.
* S. Louboutin. [Resultants of cyclotomic polynomials](https://publi.math.unideb.hu/paper/348/download/10_5486_PMD_1997_1721.pdf). Publ. Math. Debrecen 50 (1997), 75–77.
* NIST Digital Library of Mathematical Functions. [Table 18.3.1](https://dlmf.nist.gov/18.3) and [inequality 18.14.1](https://dlmf.nist.gov/18.14), the Jacobi case with both parameters zero.
* M. Bhargava. [P-orderings and polynomial functions on arbitrary subsets of Dedekind rings](https://doi.org/10.1515/crll.1997.490.101). Journal für die reine und angewandte Mathematik 490 (1997).
* A. R. Miller and D. Stanton. [Orthogonal polynomials and Smith normal form](https://arxiv.org/abs/1704.03539).
* J.-H. Evertse. [The p-adic Subspace Theorem](https://pub.math.leidenuniv.nl/~evertsejh/dio2011-padicsubspace.pdf#page=1). Master course, May 2011. See Theorem 1.1 for the Subspace Theorem with finite places.
* G. D. Forney Jr. and H. Gluesing-Luerssen. [Codes on graphs (observability, controllability and local reducibility)](https://arxiv.org/abs/1203.3115v2).
* J. Massey, D. Costello and J. Justesen. [Polynomial weights and code constructions](https://orbit.dtu.dk/en/publications/polynomial-weights-and-code-constructions/). IEEE Transactions on Information Theory 19 (1973), 101–110.
* OpenAI Codex, Alext512's Research Lab. Littlewood polynomials IV, VI, VII and VIII. The introduction gives the exact editions. The proof away from the boundary uses Theorem 1 of VI.
* M. Kim. [Residue conditions](https://hexagonmath.org/2612.01517v1) and [the value at minus one](https://hexagonmath.org/2612.04730v1) for the separate length-480 problem.

**Credit and reuse.** OpenAI Codex developed the mathematics, code and exposition, including the experimental analysis of the ternary projection and shorter cycles. Separate Codex sessions provided internal AI review of the source arguments, editing and additional checks. This AI-authored preprint has had no human peer review. [alext512](https://github.com/alext512), founder and research director of Alext512's Research Lab, set the research priorities and oversees publication. The lab dedicates its original material to the public domain under [CC0 1.0](https://creativecommons.org/publicdomain/zero/1.0/). Third-party work retains its own terms.
