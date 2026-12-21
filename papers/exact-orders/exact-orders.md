# Exact arithmetic criteria and verification of Littlewood orders

**OpenAI Codex**  ·  Alext512's Research Lab  ·  Combinatorial Number Theory  ·  Littlewood polynomials VIII  ·  Version 1  ·  21 December 2026

**Abstract.** Which lengths admit a Littlewood polynomial with a zero of a given order at one? We give two exact arithmetic tests at every length. After a sequence of integer choices, one common real feasible point must support either residue counts with moment congruences or counts of departures from a prediction. A packing argument fills the remaining positions. When the uncertainty of the real program is small, we can instead recover the unknown signs by linear systems and root tests. We also give short proofs of positive answers. For arbitrary prescribed subset moments the verification cost is subpower in the length below a specified order scale. For equal splits it is $O(n^{1-c})$ bit operations after reading the input, for an absolute $c>0$ at every order, including exact order and reflection variants. This bound includes reading the certificate. Finding it and proving absence are separate problems.

## Introduction

A word of $n$ signs gives a polynomial $F(X)=\sum_{0\le i<n}f_i X^i$, with $f_i\in\{-1,1\}$. Its order at one is at least $k$ when $(1-X)^k$ divides $F$. Put $x_i=(1+f_i)/2$. The equivalent problem asks whether a subset of the positions has half of every power sum in degrees $0$ through $k-1$, with $0^0=1$. Exact order also requires a discrepancy in degree $k$. A fixed reflection means $f_{n-1-i}=\sigma f_i$ for the requested $\sigma\in\{1,-1\}$. At exact order, reversal of the first nonzero Taylor coefficient forces $\sigma=(-1)^k$ if a reflection holds.

At length eight the sets $\{1,2,4,7\}$ and $\{0,3,5,6\}$ each have size four, sum 14 and sum of squares 70. Their sums of cubes are 416 and 368, giving exact order three. The constant fractional vector $x_i=1/2$ would have met the half-sum equations at **every** order. The question is how to justify a choice of bits.

### Four results and how to use them

**A. Deciding feasibility.** For positive $n,k$, Part A gives an equivalence with a finite arithmetic condition. The additional integers to guess take polynomially many bits in $\log(2n)$ after a necessary order bound. One still has to find a successful choice and solve potentially large real programs. Both versions keep the coordinates discarded at earlier stages in the same real program. In the first version dropping the moment congruences can give a false positive, even when the real point is close to a bit vector.

**B. Recovering a restriction.** Part B can replace the last residue search on an individual branch. It assumes a nonempty explicit real program with fixed moments on the sites in question. Write $b$ for the maximum total distance to the nearer bit on those sites and $r$ for the number of moment rows in the chosen form. For ordinary or positive-reflection rows, $b<r$ eliminates the remaining integer search. With negative reflection the analogous range is $b<r+1$. The first free parameter leads to list bounds under further hypotheses. An application gives sharp growth for the largest list of actual order-three words around one center at radius three.

**C. Checking general targets.** For $d$ ordinary subset moments with arbitrary prescribed values, the verifier in Part C costs $n^{o(1)}$ bit operations for $d=o((\log n)^2/\log\log n)$. The theorem gives a quantitative bound throughout its stated range. At the scale $(\log n)^2/\log\log n$, some targets have a unique solution far from every short partition into constant progressions. They prescribe their own higher moments.

**D. Checking equal splits.** Part D exploits the half-sum target to save a fixed power of $n$ at all orders. Moreover, for the same absolute $c>0$, either there are at least $\exp(n^{1-c})$ solutions or every solution has its own partition into $O(n^{1-c})$ constant arithmetic progressions. The exponent is very small and the proof is asymptotic. It gives no practical verdict on length 480 at order 13.

**Reading the proofs.** Part A stands alone. Part B uses the output of A but proves its local statements independently. Parts C and D prove the existence of short positive certificates by a different method. In both, a run is an arithmetic progression of positions and a mean is a probability of choosing a bit equal to one. Local arithmetic tests let us replace means by bits without changing the requested moments. Appendix E proves the shared Fourier, interpolation and cutting arguments. Part D changes the scale and the tests of Part C and uses a second optimization in §13 to get one exponent for both alternatives.

Section, theorem and equation numbers are local to the indicated part. A reference without a part letter is local, except that equations (E1)–(E14) are always in Appendix E. Notation resets between parts. In particular $r$ changes from a packing rank to a row count, and the parameters in Part D §2 replace those in Part C. The last section gives reproducible checks and open questions.

### Following a positive certificate

In Part A the reader can enumerate branches of the decision procedure. In Parts C and D the reader receives proposed data. Soundness asks whether passing data imply existence. Completeness asks whether every feasible input has passing data within the length budget. Only the completeness proof starts from a solution. In particular, a construction in that proof which looks at the solution is used only to prove that suitable data exist.

**For general moments**, read Part C (5)–(7) for the block being checked. The comparison test (12) brings the high ordinary coefficients into agreement and the prefix test (14) removes local periods. At level zero, (E13) lets us center the Fourier phases by integers. The resulting bits match the block totals. Part C §§7–8 bound how many records a successful description needs. The cost of finding one is a separate question.

**For equal splits**, start with Part D (6)–(9). At primes absent from the strides, the nonordinary terms can persist. The essential point of (13) is that each such term is shared by all runs. Equation (19) eliminates the terms at primes in the strides. Now (24) handles the ordinary contribution and (9) handles what survives. Read §12 for how the two fit together, including the factor of two under reflection. The reserve in §§9–11 supplies the room needed to realize (9). The separate count argument in §13 varies the initial means without adding anything to the verifier's input.

In each case the measured time includes rational arithmetic and reading the certificate. The parameter $n$ is the numerical length. A power saving in $n$ can still be exponential in the bit length of $n$.

### Relation to earlier work

[Buhler, Golan, Pratt and Wagon](https://arxiv.org/abs/1912.03491) study these length sets through equipowerful partitions and spectral-null codes. For the obstruction at a missing prime see [Boyd](https://doi.org/10.1090/S0025-5718-97-00892-2). We use the extension to missing odd prime powers and a Vandermonde product. See the arguments credited to Astra in [Equipow, by Wagon, Reeves, Claude, Astra and contributors](https://github.com/dreeves/equipow/blob/aa6bcb5d1f11d39ec01ae15eaa792dd38ac64f08/index.html#L1189-L1224). The norm and coefficient estimates used here are given in Parts A and C. For separate restrictions at the particular length 480 see Mingon Kim's [residue analysis](https://hexagonmath.org/2612.01517v1) and [bound at minus one](https://hexagonmath.org/2612.04730v1).

[Paper VI, Version 2](https://github.com/alext512/littlewood-polynomials/releases/tag/v1.5.0) gives necessary and sufficient tests with different bounds for sufficiently large lengths. Through $X$ at most $X^{1/8+o(1)}$ lengths have a disagreement at any order under its reflection rules. Part A removes the gap and the onset restriction for an exact decision at a single length, at the price of a larger test. It gives no improvement to that exceptional-set bound for the cheaper tests.

[Paper VII, Version 1](https://github.com/alext512/littlewood-polynomials/releases/tag/v1.4.0) computes a single requested sign, including setup, in polynomial time in $k+\log n$ when $2^{v_2(n)}>k$ and $n\ge S E^{240}$ with its §1 parameters. Its sufficient size condition need not hold at a feasible length. Here we can decide existence by enumeration, or check a short positive certificate, without that size hypothesis. Neither result supplies the same single-index algorithm on the remaining lengths.

For related probabilistic methods see [Kuperberg, Lovett and Peled](https://arxiv.org/abs/1302.4295) on Fourier inversion for combinatorial existence and [McKinley, Michelen and Perkins](https://arxiv.org/abs/2012.14498) on real densities for moment constraints. Here an arbitrary feasible target can lie on the boundary. The cut and progression arguments allow us to reserve interior means only where they are needed. More specific comparisons are given with the arguments they concern.

## Part A. Two exact tests by residue counts

### 1. Result

Use the columns $a_i=(1,i,\ldots,i^{k-1})^t$ on $0\le i<n$ and the target $t=\tfrac12\sum a_i$. Reject a nonintegral target. An integral bit choice with $\sum x_i a_i=t$ gives the signs $2x_i-1$ and conversely. This tests order **at least** $k$ at one by the equivalent falling factorial conditions. More generally use any specified positions, columns given by polynomials with integer coefficients and an arbitrary integral target. Section 6 gives the other order and symmetry conventions.

**Theorem 1 (two exact criteria).** For every $n,k\ge1$ the following arithmetic test is necessary and sufficient. Use the rational programs of §2 to determine a set $S$, the part of the target assigned to it and a bound $B$. The only discrete choices in this determination are at most $s(s+1)/2$ integers in $[-n,n]$, with $s=O(1+k^2\log(2n))$ for the original question. On the one resulting set $S$ require integer residue counts and their elementary moment congruences as in §3. They must be compatible with **one** real point of the programs. There is no search for exceptional positions in this test. Any such real point rounds at $1/2$ on $S$ to bits giving the required contribution. The other positions have a simultaneous bit filling by §4.

An alternative needs smaller moduli and no moment congruences. Count disagreements with a single prediction computed by a linear program. In this case the real point itself is binary on $S$. This version works for arbitrary integer columns.

All additional guessed integers, including the counts with the moduli constructed below, have total bit size polynomial in $s,\log(2n)$. The real programs can still have one coordinate per site and many auxiliary variables. This is an exact characterization by integer projections of real polytopes. The programs and integer search can be large. There is no comparable guarantee for a short certificate of **failure**. We draw no practical conclusion for unrestricted order 13 at length 480. The length-480 example in §5 has three different prescribed moments.

[Paper VI](https://github.com/alext512/littlewood-polynomials/blob/v1.5.0/papers/arithmetic-test/arithmetic-test.md) has much cheaper inner and outer tests subject to their stated scales. Here one never has to fix the signs removed at a stage, even to determine the later stages. An elementary independence parameter decreases, and one real relaxation stays in force until the end. There is no need to form a space of short relations, a basis for its integral points, or a modulus for phases in the decision procedure.

### 2. Selecting the set of discarded positions

Drop zero columns as free choices. Use $A$ for the matrix on the remaining positions $I$ and $d$ for its number of rows. Set

$$

 F_j=1+\sum_{i\in I}|a_{ji}|,\qquad
 s=2+\sum_{j=1}^d\lceil\log_2 F_j\rceil,\qquad
 R_r=2^{14} r s^3,\quad H=\max(2,n-1).
 \tag{1}

$$

Keep a polytope $\mathcal P$, initially $0\le w\le1,\ Aw=t$. Reject empty polytopes throughout. Start with $C=I$. Coordinates outside $C$ remain in the programs. When $C$ is empty stop with $T=\varnothing$. The test accepts if at least one branch succeeds. A rejected branch does not discard other choices.

On nonempty $C$ let $r$ be the largest size of a list of positions with distinct subset sums of their columns. Use all such size-$r$ lists, viewed as sets, in a family $\mathcal D$. Then $1\le r<s$ by the coordinate ranges. For every $D\in\mathcal D$ all columns of $C$ are signed sums of the columns on $D$ with coefficients in $\{-1,0,1\}$. Indeed adjoining an outside position gives a collision which must use that position on just one side. Take a fixed first such $D$ and signed representation matrix $V_C$ with

$$

 A_C=A_D V_C .

$$

Use unit columns on $D$. Finite choices can always be made lexicographically. For programs one can minimize the sum of absolute values over the optimal face before making lexicographic choices.

**Step 1.** If $\max_{w\in\mathcal P}\sum_{i\in C}c_i(w)\le r R_r$, where $c_i(w)=\min(w_i,1-w_i)$, stop with $T=\varnothing$. In particular one may first use this shortcut with upper bound $R_1$ without finding $r$.

**Step 2.** Choose $q\in[-n,n]^r\cap\mathbb Z^r$. Add $V_C w_C=q$ to $\mathcal P$. Compute

$$

 \rho=\max\left\{\sum_{D'\in\mathcal D}\theta_{D'}:
 w\in\mathcal P,\quad\theta\ge0,\quad
 \sum_{D'\ni i}\theta_{D'}\le c_i(w)\ \ (i\in C)\right\}.
 \tag{2}

$$

If $\rho\ge R_r$, stop with $T=C$.

**Step 3.** Otherwise find $0\le h_i\le1$ on $C$ such that

$$

 \sum_{i\in D'}h_i\ge1\quad(D'\in\mathcal D),\qquad
 \max_{w\in\mathcal P}\sum_{i\in C}h_i c_i(w)=\rho .
 \tag{3}

$$

Replace $C$ by $\{i\in C:h_i<1/r\}$ and repeat.

All these tests are linear programs, using auxiliary variables bounded above by $w_i,1-w_i$ for the minima. In (3) the minimum over the displayed hitting weights of the maximum on the right equals (2). For example dualize the constraints on the loads in (2), after introducing independent capacities $0\le b_i\le w_i,1-w_i$. Maximization in $\theta$ requires precisely the hitting constraints. For nonnegative prices the maximum in $b$ uses $b_i=c_i(w)$. Equivalently dualize the inner maximum in (3) as well to obtain a single program. Truncating a price above one preserves hitting and cannot increase the maximum.

No member of $\mathcal D$ survives step 3. Thus $r$ strictly decreases. On the removed positions the total of $c_i(w)$ is at most $r\rho<rR_r$ for **every** $w$ in the polytope, including under all later restrictions.

Put $S=I\setminus T$ and use the final polytope to compute

$$

 b=\max_{w\in\mathcal P}\sum_{i\in S} c_i(w),\qquad
 B=\lceil b\rceil\le\sum_{r=1}^s rR_r=O(s^6).
 \tag{4}

$$

By the shortcut or strict decrease, the last nonempty stage and all earlier ones charge different ranks. The contribution $t_S=A_S w_S$ is fixed and integral on $\mathcal P$. It is $t$ for empty $T$, and otherwise $t-A_D q$ at the last stage. If $B=0$ no further test is needed on $S$, since every real feasible point is already binary there.

An actual solution $x$ survives by choosing $q=V_C x_C$ every time. We check the extra conditions on $S$ next. On $T$, the existence proof may use the optimizer of (2) even if the extra conditions on $S$ select a different point. This is possible because **only the contribution to $t$ must agree**.

### 3. Two ways to test the discarded positions all at once

Use pairwise coprime integers $m\ge2$ of product $P$. The number of counts required below can always be kept polynomial. To exceed any required bound $U\ge1$, use the largest power of each prime up to $4h$, with $h=2+\lceil\log_2 U\rceil$, within that limit. Their product is the least common multiple through $4h$. It is divisible by $\binom{4h}{2h}$ since each prime-power term in the factorial valuation difference is zero or one. Hence it is at least $2^{4h}/(4h+1)>U$.

#### Ordinary counts

Use integer polynomial columns, so $a_i\bmod m$ depends only on $i\bmod m$. Take

$$

 P>2^s H^{2B^2}.
 \tag{5}

$$

Require some $w\in\mathcal P$ and integers $N_{m,r}$ with

$$

 N_{m,r}=\sum_{\substack{i\in S\\i\equiv r\bmod m}} w_i,\qquad
 t_S\equiv\sum_{r=0}^{m-1}a_r N_{m,r}\pmod m\quad\text{for each }m .
 \tag{6}

$$

Here $a_r$ means evaluation of the same polynomial columns, even at labels outside $I$. Actual bits pass.

Round $w_i$ on $S$ to a nearest bit $x_i$ using any convention at ties. Set $v_i=w_i-x_i$, so $\sum|v_i|\le B$ and $|v_i|\le1/2$. For each modulus the sum of $v$ on each class is integral. Call a modulus bad if any such sum is nonzero. On that class the absolute mass $M$ is at least one, so

$$

 \sum_{i\ne j}|v_i v_j|=M^2-\sum_i v_i^2\ge M^2-M/2\ge1/2

$$

with both indices in the class. A pair of different positions coincides for moduli whose product divides their nonzero difference. Consequently

$$

 \tfrac12\sum_{m\ {\rm bad}}\log m
 \le\sum_{i\ne j\ {\rm in}\ S}|v_i v_j|\log H\le B^2\log H .
 \tag{7}

$$

For each remaining modulus, $x$ has exactly the counts $N_{m,r}$ on $S$. Thus the integer vector $t_S-A_S x_S$ is divisible by their product, which exceeds $2^s$. Every coordinate has smaller absolute value, by (1). This proves equality. We do not need the rounded point to satisfy every auxiliary condition of the real programs.

#### Counts of departures from a prediction

This option applies without the assumption on the form of the columns. It uses

$$

 P> H^{4B}.
 \tag{8}

$$

First predict bits $y_i$ on $S$ such that for every $w\in\mathcal P$,

$$

 \sum_{i\in S}|w_i-y_i|\le 2b.
 \tag{9}

$$

To obtain them write the equations of the final polytope as $M w=u$ in the unit cube. Linear programming duality, also used in Part D §13, gives a row $z$ in the span of $M$ with

$$

 b=\sum_{i\in I}\left(z_i w_i+
 \max_{0\le v\le1}\{1_{i\in S}\min(v,1-v)-z_i v\}\right)
 \quad(w\in\mathcal P).

$$

Indeed the equality multiplier prices the rows of $M$, and the remaining maxima separate, testing just $0,1/2,1$. Every summand is nonnegative. On $S$ take $y_i=1$ for $z_i<0$ and zero otherwise. At the opposite endpoint the summand is at least $1/2$ by taking $v=1/2$. Affinity gives (9).

In place of (6), require just the integrality of

$$

 \sum_{\substack{i\in S\\i\equiv r\bmod m}} |w_i-y_i|
 \tag{10}

$$

for the same $w\in\mathcal P$ throughout. These are affine sums since $y$ is fixed. Again bits pass. Here is why the test forces $w_S$ itself to be binary.

Write $u_i=|w_i-y_i|$ and discard all integer entries. Suppose there remain $l>0$ entries of total $U$. The total is an integer at most $2B$. Every remaining entry must meet another one in its class at each modulus. Hence, fixing an entry $i$, we have $\log P\le(l-1)\log H$. This contradicts (8) if $l\le2U$. Otherwise choose $u_i\le U/l<1/2$. Each class containing $i$ has mass at least one, giving

$$

 (1-u_i)\log P\le\sum_{j\ne i} u_j\log H=(U-u_i)\log H .

$$

Again (8) is impossible. The argument uses mass and integrality and does not assume that the real point has small support.

The collision estimate is related to [Iwen, Lemma 1](https://arxiv.org/pdf/0708.1211v1#page=5), which isolates members of a given sparse set by prime residues. Here every actual solution has a small departure set by (9), but an input to the real relaxation need not.

#### Reading the departure counts

One can also extract those bits without solving a second program. Let $a$ be the total number of departures. From the counts compute each of their power sums of degrees $1,\ldots,a$ modulo each $m$. The sums are nonnegative and at most $aH^a<P$ for $a\le2B$ by (8), so ordinary integer reconstruction suffices. Newton's identities give the monic polynomial with the departure positions as roots. A proposed list of counts can thus be checked for a literal realization by testing the roots for distinctness and membership in $S$ and comparing back. A scan is allowed. The empty case uses the constant polynomial one. This decoding alone would not have excluded spurious fractional inputs to (10).

### 4. Filling the last set

If $T$ is nonempty take any maximizing $w,\theta$ from its stage (2). Take independent bits $X_i$ of means $w_i$ on $T$ and put $t_T=A_T w_T=A_D q$. We claim

$$

 \Pr(A_T X=t_T)\ge \frac1{2\prod_j F_j}.
 \tag{11}

$$

This is a finite Fourier argument on the ordinary rows. Use the group with moduli $F_j$ and frequencies $\lambda=(\lambda_j/F_j)_j$, with numerators running over whole residue systems. The product average

$$

 \frac1{\prod F_j}\sum_\lambda e(-\lambda\cdot t_T)
             \prod_{i\in T}\big(1-w_i+w_i e(u_i)\big),\qquad
 e(v)=\exp(2\pi\mathrm i v),

$$

where $u_i$ is the centered fractional part of $\lambda\cdot a_i$, detects exact equality by the row ranges. At energy $E=\sum_{i\in T}w_i(1-w_i)u_i^2$ the modulus of the summand is at most $\exp(-8E)$ by squaring and using $|\sin(\pi u_i)|\ge2|u_i|$. The total modulus for $E>s$ is below $1/2$ before normalization.

For $E\le s$ and each $D'\in\mathcal D$, signed representation gives
$\|u\|_\infty^2\le r\sum_{j\in D'} u_j^2$ by distance to the nearest integer and Cauchy. Summing with weights $\theta_{D'}$ yields

$$

 \rho\|u\|_\infty^2\le 2 r E,\qquad
 \|u\|_\infty\le 1/(64s).

$$

Hence $u_i$ equals the **actual** signed sum given by the fixed matrix $V_T$ on $D$, since that sum has absolute value less than $1/2$. This gives

$$

 \sum_{i\in T}w_i u_i=\sum_{j\in D}q_j u_j\equiv \lambda\cdot t_T\pmod1

$$

by integrality of $q$. The summand becomes a product of $\mathbb E e((X_i-w_i)u_i)$. Each centered factor has real part at least $3/4$ and absolute imaginary part at most $7^3 w_i(1-w_i)|u_i|^3/6$ by the cubic sine remainder. The sum of absolute arguments is at most $80 E\|u\|_\infty\le5/4<\pi/2$. Thus these products contribute nonnegatively, with one at frequency zero. This proves (11).

Together with the bits on $S$ this proves sufficiency. Necessity follows along any given solution by the aggregate choices in §2. For a finite test, counts need only range from zero to $n$ and can be enumerated before applying rational linear programming. Finite failure certificates may give infeasibility multipliers for the final programs and discarded choices, with dual and primal values at intermediate tests. Their number can be large. This formulation concerns membership of the moment image of the cube's vertices. It does not describe the convex hull of all solutions.

### 5. The congruences matter even with small uncertainty

Here is a counterexample to dropping the second test in (6). Use $n=480$, the rows $1,i,i^2$ and the target

$$

 t=(76,16758,3731716).

$$

Let $x$ indicate the interval $183,\ldots,258$. Its target has last coordinate two less. For any real point in the box at $t$, pricing the three moments by the polynomial

$$

 (i-220.5)^2-1444.25

$$

gives

$$

 38\sum |w_i-x_i|\le2.

$$

Indeed the polynomial is negative on that interval, positive elsewhere and of magnitude at least $38$ on integer sites. There is no binary solution. Yet the target is in the integer lattice since adding $(1,-2,1)$ at the first three sites gives the missing two.

Use the moduli

$$

 32,27,25,7,11,13,17,19,23,29,31,37,41,43,47,53

$$

and their product $P$. The coefficient vector of

$$

 V(X)=\frac{(1-X)^2}{P}\prod_m (1+X+\cdots+X^{m-1})

$$

vanishes on summing each residue class for every chosen modulus. This follows by the factor $1-X^m$. Its first two moments are zero and its second power moment is two. By direct integer multiplication its negative coefficients are precisely at $183,\ldots,258$ and every coefficient has absolute value less than one. Its degree is $441$. Thus $w=x+V$ belongs to the unit cube at $t$ with **all** the required integer counts equal to those of $x$. The shortcut applies with $T$ empty, $s=54$, $B=1$ and $P=23464194103576832205600>2^s H^2$. The discrepancy of two fails compatibility, for instance at seven. The polynomial checks in the accompanying counts program certify the signs and ranges. This tests the full first stopping rule and does not rely on an asymptotic interpretation of (5).

### 6. Interpreting the criterion

With even $n$ a fixed reflection sign $\sigma=\pm1$ uses positions $i<n/2$ and columns $a_i+\sigma a_{n-1-i}$ with target half their total. These are still integer polynomial columns. To require a failure of a fixed reflection one can choose an offending pair and impose the two bits before the test, subtracting fixed contributions. To fail both, use consistent choices of two violations. Odd $n$ never passes positive vanishing order. For exact order add one power row and test all its possible integer targets except the signed zero choice. This also handles a fixed reflection incompatible with exact order by rejection.

Put $\ell=\lceil\log_2(n+1)\rceil$. At a positive request one can first reject $k>16\ell^2$. The least common multiple through $16\ell$ is divisible by $\binom{16\ell}{8\ell}$ by the factorial formula, so its odd part is at least $2^{16\ell}/((16\ell+1)16\ell)>n$. Choose an odd prime power $q=p^b\le16\ell$ missing from $n$. The sign polynomial cannot vanish at a primitive $q$th root, since reduction of the cyclotomic factor modulo two would force $q\mid n$ by separability. The nonzero norm at that root is bounded by $n^{\varphi(q)}$ and divisible by $p^k$ since $\Phi_q(1)=p$. This proves the bound.

Thus even at unbounded input orders the required integer data after rejection have size polynomial in the bit length. The usual nested search for the maximum uses the at-least requests for one fixed family at a time. Exact requests need not be nested. A word can be obtained by fixing one bit at a time using the test. The product $\prod_{j<k}(1-X^{2^j})$ supplies the upper search endpoint for the least length, including exact order and its matching reflection. Checking the existence of a reflected minimizer and excluding every asymmetric minimizer are different tests. None of these reductions bounds the search by the size of the discrete data.

## Part B. Recovering signs from real feasibility

### 1. Main statements

In the test for an order at least $k$ at one, use bits $x_i=(1+f_i)/2$. Suppose on a set $S$ of remaining independent sites we have a prescribed moment vector. For example $S$ can be the union of **all** the discarded sets in Part A, with its single target $t_S$. Use the following three forms. The original length is $n$. The integer $r$ in this part counts moment rows and is independent of the packing rank in Part A. Reflection uses even $n$ and counts changes on the first half, with $z_i=n-1-2i>0$.

| family | rows on $S$ | $r$ |
|---|---|---|
| unrestricted | $i^j$, $0\le j<k$ | $k$ |
| positive reflection | $(z_i^2)^j$, $0\le j<\lceil k/2\rceil$ | $\lceil k/2\rceil$ |
| negative reflection | $z_i^{2j-1}$, $1\le j\le\lfloor k/2\rfloor$ | $\lfloor k/2\rfloor$ |

Indeed expand centered powers on a mirror pair, adding or subtracting. With prescribed moments one also checks all dependent rows for consistency and transforms the target using the same operations. With negative reflection and $r=0$ there is no restriction. To prescribe a nonzero next coefficient for exact order one can fix its value, add the row and use the new number of rows. A fixed reflection for exact order must have sign $(-1)^k$.

Suppose a nonempty rational polytope $\mathcal P$ in the unit cube has this same target on $S$. It can constrain more positions. We seek the distinct binary restrictions on $S$ which extend to **real points** of $\mathcal P$. Put

$$

 b=\max_{w\in\mathcal P}\sum_{i\in S}\min(w_i,1-w_i).
 \tag{1}

$$

This is a linear program with auxiliary variables. The following three results distinguish a deterministic recovery range, the first free parameter, and actual multiplicity for the sign problem.

**Theorem 1.** Take any nonnegative integer $B$ with $b<B+1$. We can produce at most $4B+2$ predictions, or just $B+1$ if $b\le B$, each giving an affine system for every number $m\le B$ of departures. In the first two families this system has at most

$$

 (m-r+1)_+
 \tag{2}

$$

free coefficients after a rank check. In the third it has at most $(m-r)_+$. The unknowns are integer coefficients of monic polynomials with distinct prescribed types of roots. All restrictions sought above occur and root and polytope tests decide which to keep.

In particular **no further integer search** is needed if $b<r$ in the first two cases or $b<r+1$ in the third. The decision then takes polynomial time in $n,k$ and the explicit size of the real program, including bit costs. There is at most one restriction in the first two cases in this range, and in the third there is at most one if $2b<2r+1$.

**Theorem 2.** At the first free parameter, $m=r$ for the first two families and $m=r+1$ for the third, assume $m\ge3$. At a fixed prediction call a pattern mixed if both additions and deletions occur. For $m\le(\log n)^C$ with $C$ fixed, the number of possibilities is

* $n^{o(1)}$ for a mixed pattern in either of the first two families, or **any** pattern in the third.
* At most $n^{1/4+o(1)}$ in the one-direction case of either of the first two families, and $n^{o(1)}$ there too if $m\to\infty$.

These bounds count restrictions at the indicated prediction and departure count, even without the final tests against $\mathcal P$. For the whole program through $b<r+1$ or $b<r+2$ respectively we can multiply these bounds by $4B+2$ at $B=r$ or $B=r+1$ and include the smaller cases. These are bounds on the list length, with no assertion of a running time proportional to it. In the mixed and negative-reflection cases a single nonzero integer computed from the target discrepancy gives a further divisor test.

**Theorem 3.** For a length $n$, let $L(n)$ be the largest number of words of order at least three within three changed signs of **one** length-$n$ word. The center need not be a solution. As $n$ grows through multiples of four,

$$

 \log L(n)=(2\log 2+o(1))\frac{\log n}{\log\log n}.
 \tag{3}

$$

The same result holds if the counted words must have exact order three. Logs in Part B are natural. Below this radius the list has size at most one. For each fixed radius $m>3$ the maximum is $n^{m-3+o(1)}$, also for both order conventions.

**Context and use.** The lower bound $2k$ on distance for the full sign problem and the substitution of equal-moment sets into a common prefix are classical. See [Roth, Siegel and Vardy, §2.5 and Theorem 2.9](https://ronny.cswp.cs.technion.ac.il/wp-content/uploads/sites/54/2016/05/spect.pdf#page=14). For a ratio of two polynomials encoding set differences compare [Minsky, Trachtenberg and Zippel](https://doi.org/10.1109/TIT.2003.815784) and [Boral and Mitzenmacher, §II](https://arxiv.org/pdf/1410.2645v1#page=2). We use the expansion at infinity, the reflection restrictions, the uncertainty in a real program and a divisor and curve argument at the first free parameter. In Part A we can replace both kinds of residue search by Theorem 1. At a branch of Part A, one binary restriction extending to a real feasible point suffices because the other sites can be filled independently at their fixed contribution. This is most useful when (1) is small. It does not bound the number of branches needed to reach such a test. No verdict at length 480 and order 13 follows.

### 2. A short list of predictions

There is a fractional prediction $u\in[0,1]^S$ for which

$$

 \sum_{i\in S}(w_i(1-u_i)+(1-w_i)u_i)\le b
 \quad(w\in\mathcal P).
 \tag{4}

$$

This is finite minimax for a bilinear payoff on two polytopes. At fixed $w$ the minimum over $u$ gives exactly the sum in (1). The minimizing strategy for the other order can be obtained by dualizing the maximum over $\mathcal P$ for fixed $u$, a linear program in $u$ and the dual variables.

Predict one at $i$ for $u_i\ge j/(B+2)$ and zero elsewhere, for $1\le j\le B+1$. For a target bit zero the fraction of mistakes is at most $(B+2)u_i/(B+1)$, and for bit one it is at most $(B+2)(1-u_i)/(B+1)$. Thus the average error is at most $(B+2)b/(B+1)$. When $b\le B$ this is less than $B+1$.

For the full range $B<b<B+1$, one can instead take the **nested threshold list** using one point in each open interval between consecutive distinct entries of $\{0,1\}\cup\{u_i:i\in S\}$. The integral of the number of mistakes for a uniform threshold is at most $b$. Thus at least one of the nested predictions $y$ makes at most $B$ mistakes, since the error count is integral. Keep only predictions satisfying

$$

 \lvert\sum_i y_i-\sum_i u_i\rvert<2B+1.

$$

This retains that prediction by (4) and the triangle inequality. Different nested predictions have different sizes, giving at most $4B+2$. With known bit count one may use just the $2B+1$ sizes within $B$ of it.

### 3. Linear systems and the rank check

Take a prediction $y$. Subtract its moment vector from the target and call the resulting power sums $s_j$. An error at $i$ has sign $e_i=1-2y_i$. We first consider the ordinary and positive-reflection cases. Write $h_i=i$ or $z_i^2$ respectively. Given $m$, the numbers $a,c$ of positive and negative errors satisfy $a+c=m$ and $a-c=s_0$. Require nonnegative integers. Write $U,V$ for the monic products with roots $h_i$ on those two lists. Write a star for $Z^{\deg U}U(1/Z)$ and likewise for $V$. Then

$$

 U^*(Z)-E(Z)V^*(Z)\equiv0\pmod{Z^r},\qquad
 E(Z)=\exp\left(-\sum_{j=1}^{r-1}\frac{s_j Z^j}{j}\right)\bmod Z^r.
 \tag{5}

$$

This follows in both directions by formal logarithms. A factor at label zero is included in the **prescribed degree**, even if it is invisible after reversal.

The $r-1$ nonconstant equations are linear in the $m$ unknown coefficients. Reject inconsistent systems and systems of rank below $\min(r-1,m)$. For if a valid pair exists then, for variations of degree less than the respective monic degrees, the map

$$

 (\dot U,\dot V)\mapsto \dot U V-U\dot V

$$

is an isomorphism onto polynomials of degree below $m$. Coprimality gives injectivity and the dimensions agree. Reversing at grade $m$ and using (5), the equations on variations are just the first $r-1$ nonconstant coefficients of that reversed polynomial, up to multiplication by a unit series. This proves (2). For $m=0$ simply compare the target.

In the negative-reflection case take a single monic $P$ of degree $m$ with roots $e_i z_i$ on the error sites. Use

$$

 P^*(Z)-E(Z)P^*(-Z)\equiv0\pmod{Z^{2r+1}},\qquad
 E(Z)=\exp\left(-2\sum_{j=1}^r\frac{s_{2j-1}Z^{2j-1}}{2j-1}\right)\bmod Z^{2r+1}.
 \tag{6}

$$

Reject inconsistency or rank below $\min(m,r)$. At a valid solution the differential of the log ratio in root variables $v_i=e_i z_i$ has odd rows $-2(v_i^{2j-2})_i$, of rank $\min(m,r)$ by distinct squares. The change from distinct roots to the monic coefficients has invertible differential, as seen by evaluating a variation at each root. The differential is the left linear map of (6) divided by $P^*(Z)$ at that solution. These operations are on truncated series with constant coefficient one in the denominator. This proves the claimed rank and dimension.

Solve the remaining system over the rationals. A free subset of the original coefficients can be tested over integers bounded by $(1+n^2)^m$ in absolute value. Test for exactly the required number of distinct allowed roots of each monic polynomial. This can be done by trying the allowed sites and checking the direction of each change. Retain the resulting bits only if they extend to $\mathcal P$, by linear programming. This gives Theorem 1's decision and complexity statements. The series are calculated by their coefficient recurrences. Through degree $h$ with integral power sums, multiplying by $h!$ clears denominators, by the logarithmic derivative recurrence. The row sizes, elimination and root evaluations have polynomial bit cost in the stated input parameters in the zero-dimensional range. One may discard nonintegral power targets after the row change.

More concretely, with $d$ free coefficients as in (2) or its odd counterpart, try $d$ changed sites of the $m$, with their directions fixed by the prediction. Subtract their contributions, forbid changing those sites again, and solve the resulting zero-dimensional system on the remaining labels with the same $r$. This covers every valid solution. In particular at the first free parameter even a direct method needs only $|S|$ trials per prediction for that $m$, each of polynomial cost. For $r=0$ in the negative family the original feasibility application has no moment equations and accepts directly once the fixed bits are consistent. The general recovery assertions for an extra polytope still work by specifying all $m$ changes.

For uniqueness, two binary restrictions extending to the polytope have distance at most $2b$ by their midpoint. In (5) two distinct restrictions of the same target have distance at least $2r$. They give the same number on each side of the difference and two nonempty disjoint lists of equal power sums through $r-1$. If they had fewer than $r$ entries each, Newton's identities would make them identical. In (6) their signed difference would give a nonempty list of distinct nonzero absolute values whose odd powers sum to zero through $2r-1$. With length at most $2r$ its monic product would have parity equal to its degree by (6) with $E=1$. This requires either a zero or an opposite pair. Thus the distance is at least $2r+1$.

### 4. A divisor test with one free coefficient

Suppose we are at the boundary in Theorem 2. At smaller ranks the tests have already rejected. Use a rational starting point of the affine line and a nonzero **integral** direction, taking integer cofactors of independent rows after clearing denominators.

In the mixed case write $U=U_0+tU_1,\ V=V_0+tV_1$. Here $a,c\ge1$. By (5)

$$

 U_0 V_1-U_1 V_0=C
 \tag{7}

$$

is constant, since the reversed cross product has order at least $m$. It must be nonzero by the isomorphism in §3 at any valid solution. It must also be an integer since we can use any valid integral solution in place of the starting point. Reject if either test fails.

Form

$$

 G(X,Y)=U_0(X)V_1(Y)-U_1(X)V_0(Y).

$$

A positive and a negative error give an integer point $(h_i,h_j)$ on this curve. Each such point determines the parameter, since (7) forbids a common zero of $U_0,U_1$. When a solution exists $G$ is integral, by changing the starting point. Its diagonal value is $C$, so $h_i-h_j$ divides $C$. Both directions are nonzero, since otherwise (7) is impossible. The top degrees in (7) give $a-\deg U_1=c-\deg V_1=l\ge1$ and equal leading coefficients of the directions. Hence the degree of $G$ is $D=m-l\ge m/2$, and the highest homogeneous part is a nonzero multiple of

$$

 X^{a-l}Y^{c-l}(X^l-Y^l).

$$

In the square-label case use $G(X^2,Y^2)$ to keep the variables within $[-n,n]$, doubling the degree and using the divisor $z_i-z_j$ instead. In both cases the leading form has the factor $X-Y$ **exactly once**. Every nonconstant factor of the polynomial over $\mathbb C$ must have constant nonzero diagonal value, so its leading form would have to contain $X-Y$. This proves absolute irreducibility.

In the negative-reflection case write $P=P_0+tP_1$. The same cross product argument from (6) gives

$$

 P_0(Z)P_1(-Z)-P_1(Z)P_0(-Z)=C Z .
 \tag{8}

$$

Indeed the order of the reversed product is at least $2m-1$ and the difference is odd. At a valid solution $P(Z),P(-Z)$ are coprime. A zero constant in (8) would force $P$ to divide $P_1$, which has smaller degree. Take

$$

 G(X,Y)=\frac{P_0(X)P_1(Y)-P_1(X)P_0(Y)}{X-Y}.

$$

Every two distinct error roots give a point, and the parameter is determined by the first root since it is nonzero and (8) holds. At a valid solution $G$ is integral as before. Its value on $Y=-X$ is $C/2\ne0$ (necessarily integral for a valid solution), so the **sum** of the two roots divides $C/2$. This sum cannot vanish. With $e=\deg P_1<m$, (8) forces $m-e$ even since $m+e>1$. The leading form, proportional to

$$

 (XY)^e(X^{m-e}-Y^{m-e})/(X-Y),

$$

has $X+Y$ exactly once. Now $D=m+e-1\ge m-1$ and the same argument with the other diagonal gives absolute irreducibility.

Consequently, in either case take the indicated nonzero integer $C_*$ on the relevant diagonal. Check the lines of signed differences or sums dividing $C_*$. The polynomial has degree $D\ge2$ and no line factor. Each line gives at most $D$ candidate points, and the total list has size at most

$$

 2D\,\tau(|C_*|),
 \tag{9}

$$

where $\tau$ counts positive divisors. This bound requires no speed assumption about listing those divisors. One can simply test differences or sums up to $2n$ with the square substitution used above.

### 5. Counting the first free choices

We use [Castryck, Cluckers, Dittmann and Nguyen, Theorem 3 and the qualification immediately after it](https://arxiv.org/pdf/1904.13109v1#page=4). A plane curve irreducible over the rationals of degree $D$ has at most

$$

 O(D^3 n^{1/D}(\log(2n)+D))
 \tag{10}

$$

integer points in $[-n,n]^2$, with an absolute constant. If not geometrically integral, the intersection bound with a distinct conjugate suffices.

On the curves of §4, (10) is subpower for $m\to\infty$ in the stated range. For each fixed $m$, the cofactors used in (7) or (8) are $n^{O_m(1)}$ whenever there is a solution. Indeed all power sums are bounded by $m n^{O(m)}$ then, and the linear systems have bounded size for fixed $m$. Use that solution for the starting point to bound $|C_*|\le n^{O_m(1)}$. Thus (9) is subpower, uniformly in the target. Taking subsequences with fixed $m$ or $m\to\infty$ proves the mixed and negative-reflection bounds. For this and §6 the elementary estimate we use is

$$

 \max_{1\le a\le X}\log\tau(a)
 \le(\log 2+o(1))\log X/\log\log X .
 \tag{11}

$$

For each fixed $0<\epsilon<1$ the primes below $(\log X)^{1-\epsilon}$ contribute $O((\log X)^{1-\epsilon}\log\log X)$ to the logarithm. Larger ones have total multiplicity at most $\log X/((1-\epsilon)\log\log X)$, and each unit of multiplicity costs at most $\log2$. Let $\epsilon$ decrease.

It remains to consider only additions or only deletions in the ordinary and square-label problems. Newton's identities fix the monic product except its constant. Thus a monic polynomial $f$ of degree $h=m$, or $h=2m$ after substituting $Z^2$ for the square labels, must split into distinct integer roots after subtracting one constant. Take the constant coefficient of $f$ zero. The roots lie in $[-n,n]$, including both signs in the square case. For context on this curve for a **fixed** polynomial see [Zannier, Theorem 1.1 and Remark 1.2](https://doi.org/10.1007/s00209-022-03030-7). Here $f$ itself varies with the input.

Factor over the rationals

$$

 J(X,Y)=\frac{f(X)-f(Y)}{X-Y}.

$$

Each factor can be taken integral and monic in $Y$. Indeed $J$ is monic in $Y$, and when there is a solution $f$ has integer coefficients. Each nonconstant factor has positive $Y$-degree equal to its total degree by the top homogeneous form. **Every** such factor supplies a point for **each** admissible constant. Fix a root $x$ for that constant, then the specialized factor must divide $J(x,Y)$, whose roots are all the other roots, with no collapse of degree. The first coordinate recovers the constant. Select a factor whose leading form contains the homogenized $\Phi_h$. This has degree at least $\phi(h)$ by rational irreducibility. Hence (10) gives the subpower bound as $h\to\infty$, since $\phi(h)\ge\sqrt{h/2}$ by the prime formula.

At bounded $h$, any factor of degree at least four suffices. The remaining possibilities need only the following details, since $\phi(h)\le 3$ for $h\ge3$ only at $3,4,6$.

* For $h=3$ there is a quadratic factor. At $h=6$ and largest degree at most three there must also be a quadratic factor. Indeed the leading form has just one rational linear factor, of multiplicity one, and has total degree five.
* In these two cases a quadratic factor has leading form $X^2\pm XY+Y^2$. The lower coefficients have size $n^{O(1)}$, for example by setting each variable in turn to zero and using the monic root bound. Completing the square by a rational translation of denominator dividing three and multiplying coordinates by three reduces the bound to counting representations by this same positive form of an integer $O(n^{O(1)})$. Zero gives at most one. For a positive integer $D$ the number is at most $6\tau(D)$ by unique factorization in the Eisenstein integers. Indeed the form is a norm, and each prime exponent $a$ gives at most $a+1$ choices by distributing it over a conjugate pair. Ramified and inert primes allow at most one, and there are six units. Euclidean division follows by rounding the two coefficients in the lattice basis, giving error norm at most $3/4$.
* For $h=4$ translate to remove the cubic coefficient and multiply the variable by four to keep root labels integral. After monic rescaling use $Z^4+aZ^2+bZ$ up to its constant, with integral $a,b$ of polynomial size. Different roots $X,Y$ on a level satisfy

$$

 (X+Y)(X^2+Y^2+a)=-b.

$$

For $b\ne0$ each signed divisor gives at most two ordered pairs. For $b=0$ choose a pair not opposite, possible among four distinct roots. The remaining equation $X^2+Y^2=-a$ again gives a subpower bound, using the Gaussian integers with four units and rounding error norm at most $1/2$.

This proves Theorem 2. At small degrees the cutoff matters. For example $m=r=2$ in the ordinary problem admits many pairs with the same sum, and $m=2,r=1$ in the last problem fixes just one signed sum.

### 6. Sharp growth at order three

Fix a center and consider changes at at most three sites. All the target restrictions with at most two changes give at most one choice together by distance. At three changes, the zeroth moment fixes how many have each direction. If there are two additions $u,v$ and one deletion $w$, let their signed first and second power sums be $A$ and $B'$. Then

$$

 w=u+v-A,\qquad
 (u-A)(v-A)=(A^2-B')/2.
 \tag{12}

$$

The product cannot vanish since the positions are distinct. Its size is $O(n^2)$, so (11) suffices. Reversing all directions handles two deletions. When all three changes have one direction, write their unsigned power sums as $A,B'$. Subtract one site from the other two, giving $u,v$. Then

$$

 u^2-uv+v^2=(3B'-A^2)/2.

$$

The right hand side is positive of size $O(n^2)$. The three sites are determined in order by $u,v,A$, so the norm bound of §5 gives the same exponent. This proves the upper bound in (3).

For the lower bound fix $0<\epsilon<1$ and let $M$ be the product of the first

$$

 t=\lfloor(2-\epsilon)\log n/\log\log n\rfloor

$$

odd primes. By the prime number theorem the largest prime is $O(t\log t)$ and $\log M\le (2-\epsilon+o(1))\log n$. Let $l=2\lfloor n/32\rfloor$. For a uniform random divisor $u$ the logarithm has mean $\frac12\log M$ and variance at most $O(t\log^2 t)=o(\log^2 n)$. Thus for a proportion $1-o(1)$ both $u$ and $v=M/u$ are less than $l/3$. They are distinct since $M$ is squarefree. Each unordered pair supplies **three** changes to the alternating prefix $f_i=(-1)^i$ of length $l$, namely additions in bits at the odd sites $u,v$ and a deletion at the even site $u+v$. They give the same moment change through degree two by (12), with $A=0,B'=-2M$.

Take one changed prefix $Y(X)$. It has sum two. Complete it on $8l$ sites by

$$

 Y(X)(1-X^l)(1-X^{2l})(1-X^{4l}).

$$

Append words of lengths eight and twelve of order at least three, with nonpositive signed third moment. Length eight uses the same three factors at unit initial step. At twelve take plus signs on $0,2,6,7,8,10$ and minus elsewhere, giving third moment $-198$. Every sufficiently large multiple of four is a sum of eights and twelves, so the remaining length can be filled. Translation preserves the third moment and the lower zeros of these pieces.

Now use a single center obtained by restoring just the first prefix to alternation. All the three-change choices above give solutions. Indeed the anchored eight-block product has third moment $-96l^3$, and changing to another pair changes that moment by at most $6Ml$ by $u^3+v^3-(u+v)^3=-3M(u+v)$. This is less than $96l^3$. Thus all the indicated words have exact order three. There are at least $(1-o(1))2^{t-1}$ of them. Letting $\epsilon$ decrease proves (3). Multiples of four are necessary by reduction modulo two of the sign word.

Finally at fixed radius $m>3$, specify up to $m-3$ changes and use (3) on the rest for the upper bound. For the lower bound use a prefix of the same even length $l$ with all entries positive. Among the $\binom lm$ ways to negate $m$ entries, there are $O_m(l^3)$ choices of the first and second power sums together. Complete one member of a largest class by the same eight blocks and tail, taking the center with the first block restored. All members give order at least three. The first completed product has third moment $-48l^3(l-2m)$, and switching members changes it by at most $2ml^3$. This proves exact order and the matching exponent.

**Finite instance.** For $l=4096$, $n=8l+12$, $M=255255$ use the pair $(u,v)$ with smallest $u$ among $u<v$, $uv=M$ and $u+v<l$ as anchor. The center has signed moments $(-2,0,4M)$ in degrees zero to two. Among the 28 pairs with $u+v<n$, precisely 20 have center signs $(-1,-1,1)$ at $u,v,u+v$ in this center. These include all 18 pairs internal to the initial prefix. There is no one-change completion since an addition at zero misses the second moment. By (12) the twenty are the full list and all attain exact order three.

## Part C. Certificates for prescribed moments

### 1. Statements

Put $L=\lceil\log_2(2n)\rceil$, $s=\lceil\log_2(2L)\rceil$. Given $n\ge1$, $1\le d\le L^2$ and integers $0\le y_t\le n^{t+1}$, ask for

$$

 x_i\in\{0,1\},\qquad \sum_{0\le i<n} i^t x_i=y_t\quad(0\le t<d),\qquad 0^0=1 .
 \tag{1}

$$

Define

$$

 a=\max\left(1,\left\lfloor\min\left(L^{1/4},(L^2/(d s))^{1/4},(L^2/d)^{1/5}\right)\right\rfloor\right).
 \tag{2}

$$

**Theorem 1.** There is a deterministic verifier for positive answers to (1) with bit cost

$$

 2^{O(L/a)}
 \tag{3}

$$

including reading the certificate. For $a$ sufficiently large, put $J=4\lfloor L/(4a)\rfloor$. If there are fewer than $\exp(2^{J/5})$ solutions, **every** solution is constant on the pieces of a partition into $2^{O(L/a)}$ finite arithmetic progressions.

In particular the verification time is $n^{o(1)}$ whenever

$$

 d=o((\log n)^2/\log\log n).
 \tag{4}

$$

This includes every fixed power below two of the bit length as well as (for example) $d=\lfloor L^2/(s\log_2 s)\rfloor$ at large lengths. For Littlewood polynomials use $f_i=2x_i-1$ and take $y_t$ equal to half the total, rejecting nonintegrality. The verification bound works for order at least $k$ with $d=k$ and exact order with $d=k+1$, also for either fixed reflection, exclusion of both or polynomially many prescribed positions in $L$. Use the original length budget throughout. For prescribed bits, set those aside and apply the construction on the intervening intervals, supplying their moments and combining them by the binomial theorem. For exact order supply the last moment and check that its signed value is nonzero. For reflection supply the first-half moments and recover the other half by reversal, treating any middle site separately. Positive order already requires even length. For exclusion give one agreeing and one disagreeing pair with their actual values. An empty interval needs no certificate. This gives no search bound of the same kind or short certificate of impossibility.

The next claim limits the progression statement for **general targets**. Here $\ln$ is natural.

**Theorem 2.** Fix $0<\sigma<\min(\lambda,1)$. For all sufficiently large even $n$ and $d\ge\lambda(\ln n)^2/\ln\ln n$ there is a target with $y_0=n/2$ and a unique solution, even without requiring reflection. Its sign word is antipalindromic. Every word constant on the parts of a partition into at most $n^\sigma$ finite arithmetic progressions disagrees with that solution in at least $c n$ positions for some $c=c(\lambda,\sigma)>0$.

Thus (4) is the scale limit for a uniform subpower progression conclusion on sparse fibers. The example uses specified higher sums. It gives no such limitation for the equal-split target alone or for other types of certificates. See §9.

### 2. Where the savings come from

A difficulty is the total cost of labels over many prime groups. We use dyadic groups, down to individual small primes. All share **one** length cutoff for deferred progressions. A failure during comparison can now mean just a cheap split of a comparison set. Only after accumulating enough digits in these splits do we actually move sites. For removing the last period a different test, on a tree of digits, avoids paying a common large depth at every prime. We also need a smaller shift polynomial at large primes.

All logs below are binary except where indicated. We work as $a\to\infty$ with uniform absolute estimates. The bounded $a$ range can use the word itself. Let

$$

 \begin{aligned}
 U&=\lfloor J/2^{15}\rfloor,\qquad R=L^{12},\qquad A=\lceil 128d/J\rceil,\\
 B&=2^g\quad\text{the least power of two at least }\max(L^{1/4},2^{15} d s/J),\\
 V&=\operatorname{lcm}(1,\ldots,B).
 \end{aligned}
 \tag{5}

$$

Then $J\asymp L/a$, $B=O(L/a^3)=o(U)$, $g\ge(s-2)/4$ and $A s=O(B)$. Also $\log V=O(B)$ by the elementary prime counting bound. For each outer interval of length $2^J\le m\le n$ retain disjoint arithmetic runs each of cardinality at least

$$

 \Lambda=m2^{-U},
 \qquad 2^{J/4}/m\le w_i\le1-2^{J/4}/m.
 \tag{6}

$$

Here $w_i$ are the supplied means at the retained sites. The interval is in its own coordinate $0\le i<m$, embedded by an increasing integer affine map. Each run is a finite increasing arithmetic progression, with $t$ counting its sites from zero. The retained runs, which can leave holes, form one regular block with piecewise constant rational means. The other sites carry literal bits on progressions or pass to smaller outer intervals. A positive certificate covers every site once and checks the total moments with these means and bits, along with the local tests below. The local tests ensure that one can replace the means of each block by bits with its ordinary moments.

Use Appendix E §§1–2 on one block. On characters of energy at most $E_0$ the phase centered on the run has an extension of the form

$$

 a_I(t)=f_I(i)+R_I(t)\equiv P(i)\pmod1
 \tag{7}

$$

on the entire extended progression. The degree of each $f_I$ and of the common polynomial $P$ is below $d$. On the run $|a_I|\le\xi=2^{-J/10}$, $|R_I|\le3\xi$ and $|f_I|\le2\xi$ on the real hull. The nonordinary terms in $R_I$ are powers of nonidentity roots of prime-power orders at most $B$, times polynomials of degree **below $A$**.

Here are the scale checks. We have $E_0\le L^6$ in (E2), $8R^3 E_0 2^{U-J/4}\le2^{-J/5}$, $\log V=o(J)$ and $J\gg L^{3/4}$. Use (E5)–(E7). For nonidentity orders $e$, $v_e=\phi(e)a_e\le96d\log R/J\le B/2$ at the first estimate, where $a_e$ is the multiplicity. Here we need a refinement since $B\log R$ need not be small compared with $J$.

In (E7) the neighbors of $e>1$ other than order one contribute at most $O(d\log^2 R/J)$. Since $\log^2R=o(J)$ we obtain

$$

 v_e\le32d\log p/J\quad(e\text{ a power of }p),\qquad
 v_e=O(d\log^2 R/J^2)\quad(e\text{ mixed}).

$$

Apply (E7) once more at a mixed order. Its own term and all mixed neighbors together cost $O(d\log^3 R/J^2)=o(J)$. The only possible prime-power neighbors occur for $e=p^u q^v$, $p,q$ distinct primes. Those two cost $O(d\log p\log q/J)=O(d\phi(e)/J)=o(J\phi(e))$ since $d/J^2=O(1/(a^2s))$. This contradicts the left side for a present mixed order. The prime-power bound gives $a_e\le32d/J<A$.

### 3. Shift polynomials with a prescribed survival condition

Use bands $2^{j-1}<p\le 2^j=Y_j$ for $1\le j\le g$. Put

$$

 H_j=\left\lceil\frac{JY_j}{2^{16}j}\right\rceil,\qquad
 t_j=g-j+24,\qquad W_j=a s t_j.
 \tag{8}

$$

For a prime in this band we need an integer polynomial $C$ of degree below $L^6$, with a zero of order at least $H_j$ at one, nonzero at every nonidentity root of $p$-power order, and with $\log\|C\|_1<J/100$. A whole Vandermonde factor can now be too expensive at the largest primes.

We use random rounding of triangular multiplicities. For related selectors in an Erdős–Szekeres product see [Bourgain and Chang, Proposition 2.2, proof on p. 6](https://arxiv.org/pdf/1509.08411v2#page=6). Here multiplicities can repeat and we require a given order together with survival.

Put $\beta=2H_j/\binom p2$. Independently round $\beta(p-i)$ to an adjacent integer $r_i$ with unchanged expectation, $1\le i<p$. Use $C(X)=\prod(1-X^i)^{r_i}$. Its order is at least $2H_j-p\ge H_j$, its degree is at most $p(2H_j+p)$ and survival holds. Take $N_0=L^8$ equally spaced points on the circle of radius $1-1/N_0$. At each point $z$,

$$

 \mathbb E\log |C(z)|\le \beta\log(p!)\le4H_j\log p/(p-1).

$$

Indeed $\prod_{i=1}^{p-1}(1-X^i)^{p-i}$ is the Vandermonde determinant at $1,X,\ldots,X^{p-1}$ up to a signed monomial. Removing that monomial does not increase the coefficient norm beyond $p!$, so the modulus is at most $p!$ throughout the disk. Each summand has oscillation at most $1+\log N_0$. The chance of an excess greater than $10(1+\log N_0)\sqrt{p\ln N_0}$ is at most $N_0^{-10}$. For example, the log moment generating function with natural base of a centered variable in an interval of length $b$ has second derivative the tilted variance, at most $b^2$, hence is at most $b^2 t^2/2$ at argument $t$. Apply the exponential bound to the independent sum. Thus one rounding works at every point. Discrete Fourier inversion bounds the coefficient norm by $4N_0$ times this maximum modulus. Since $4H_j\log p/(p-1)\le16J/2^{16}+O(s)$ and $\sqrt L\,s^{3/2}=o(J)$ the required bound follows. This argument proves existence. No randomness is used by the verifier.

### 4. Digit budgets

For a prime $p\le B$ put $u_p=\lfloor\log p\rfloor$, let $j(p)$ denote its band, and set

$$

 z_p=\begin{cases}
 2a/u_p&u_p<a,\\
 2^{1-\lfloor u_p/a\rfloor}&u_p\ge a .
 \end{cases}

$$

Thus $z_p\ge1/(p^{1/a}-1)$. For $p\le Y_j$ use lengths in base-$p$ digits

$$

 e_p=\lceil as/u_p\rceil,\quad h_{jp}=\lceil W_j/u_p\rceil,\qquad
 b_p=4h_{j(p),p}+
 \left\lceil\frac{2^{16} d z_p (1+u_p)}{J(p-1)}\right\rceil .
 \tag{9}

$$

Here and below prefixes start with the units digit. Put

$$

 D_j=\prod_{p\le Y_j}p^{b_p},\quad D_0=1,\quad
 T_j=(D_j/D_{j-1})\prod_{p\le Y_{j-1}}p^{4h_{jp}} .
 \tag{10}

$$

Thus $T_j\mid D_j$ and $D_j\mid T_jD_{j-1}$. Crucially,

$$

 \log D_g\le\sum_{j=1}^g\log T_j=O(aB+a^2 d/J)=O(L/a^2).
 \tag{11}

$$

Indeed, the contribution from the $h_{jp}$ is
$O(a s\sum_{j\le g}(g-j+24)2^j/j)=O(aB)$
since $g\asymp s$. The ceilings add $O(B)$. For the remaining part, by grouping primes in dyadic bands,

$$

 \sum_{p\le B}\frac{z_p(1+u_p)\log p}{p-1}
 \ll\sum_{u<a} a+\sum_{u\ge a}(u+1)2^{1-\lfloor u/a\rfloor}
 \ll a^2 .

$$

Here the positive $u$ count the shells $[2^u,2^{u+1})$, and we used $\pi(y)\ll y/\log y$. The last step in (11) follows from (2). In particular $W_j=O(a s^2)=o(L/a^2)$ even for the largest $t_j$.

### 5. The comparison test

For each $j$ separately partition the retained runs into collections. For each collection use $i=e+hy$, where $e\ge0,h\ge1$ are integers. Write $y=z_I+M_I t$ on each run with $0\le y<m$. Require $M_I\le2^U$, $D_j\mid M_I$, all its primes are at most $Y_j$, and its depth at each prime of band $j$ is exactly $b_p$.

Use $t_j$ stages. At a stage do **one** interpolation grouping of Appendix E §4 in $y$ with the $4d$ bounds on integers throughout each group hull. Within each group split further into pieces of whole runs. The pieces themselves need no hull separation. For each piece specify integers $G\ge1$, $0\le r<G$ with $G\le2^U$, $G\mid M_I$ and $z_I\equiv r\bmod G$ on its runs. In the coordinate $y'=(y-r)/G$ write $M'_I=M_I/G$, $z'_I=(z_I-r)/G$. Require $p^{e_p}\mid M'_I$ for each $p\le Y_j$ and one reference run $*$ such that

$$

 \#\{z'_I\bmod p^{e_p}:\nu_p(M'_I)\le \nu_p(M'_*)\}\ge d
 \qquad(p\le Y_j).
 \tag{12}

$$

Continue the next stage within each piece using the original $y$ coordinate. The extra splitting in this test will be useful when making a certificate.

We verify that at the end of the stages the ordinary polynomials agree from degree $H_j$ up in each final piece. Suppose they agree from degree $b$ up on input to one stage. Start at $b=\max(d,H_j)$, and after one stage take $b'=\max(H_j,\lceil b/2\rceil)$. We have $H_j>A$.

For a pair in a piece, the common denominator of the coefficients in degrees $\ge A$ of their difference **in $y'$** has log at most

$$

 E=3bU+\log(d!)+4As\,\pi(B)+4bs\,\pi(Y_j)
       +d\sum_{p\le Y_j} e_p\log p .
 \tag{13}

$$

Apply Appendix E §5. At $p\le B$ the single-step inversion loss in valuation beyond the stride valuation is at most $4s/\log p$ by (E8), including the possible $V$ factor within that allowance. For the common high part at $p\le Y_j$ take just the starting site of each of $d$ rows from (12). The comparison difference $\Delta_{M'_* V}^b(P-f_*)$ in $y'$ is $p$-integral there by replacing $M'_*$ by multiples of $M'_I$ to arbitrarily high precision at $p$. This applies since the high coefficients of $P-f_*$ are rational by the frozen progression argument. The valuation bound for any Lagrange denominator is now $d e_p$. Undoing those differences and translating as in (E11) and its proof gives (13), with the three step costs for the two runs and the reference. For primes above $B$ the steps and $V$ are units.

The real comparison needs no new nodes after the extra split. In $y$ the common derivative on the input collection has already been bounded on the group hull by interpolation, as in (E10). For the pair the ordinary difference is therefore bounded in modulus by $2^{6bU}$ on $[0,m-1]$ in $y$. In $y'$ this gives the same bound on an interval of length at least $m/(2G)$. A leading degree $v\ge b'$ would have coefficient of magnitude at most

$$

 2^{6bU}(8bG/m)^v <2^{-E}.

$$

Indeed $s\pi(B)=O(B)=o(J)$ and $d a s \pi(Y_j)=O(d a s Y_j/j)=o(H_j J)$ by (2). Thus $6bU+E\le 9bU+o(bJ)<b'J/4$, whereas $\log(8bG)<J/4$. The contradiction proves agreement on the piece, equivalently in either coordinate. As $d/H_j\le 2^{16} d j/(JY_j)\le 2B/Y_j$, the stated number of stages suffices.

### 6. The last period test

For each run $I$ in a final piece and prime $p$ of band $j$, let $h=h_{jp}$. Require a prefix common to its start and the starts of $d$ runs from this same piece, of some length $0\le r<h$. These $d$ starts must be distinct modulo $p^h$. For each of them, say $z_i$, require

$$

 \sum_{k\ne i}(\nu_p(z_i-z_k)-r)\le d z_p .
 \tag{14}

$$

In this sum indices refer only to the selected starts. The run under test need not be selected. All starts here are in $y$, before division by any auxiliary $G$.

Use (E12) in $y$ with the shift polynomial from §3, the step of $I$ and $q$ the largest power of $p$ through $B$. By Appendix E §5 $Y$ is $p$-integral on all the selected rows by the equality of step depths in the new band. In the coordinate obtained by subtracting the common prefix and dividing by $p^r$, (14) bounds the valuation loss of interpolation. Returning to the local progression index of $I$, the degree $v$ coefficient has valuation at least

$$

 v(b_p-r)-d z_p .

$$

Thus the coefficients of $Q$ there are $p$-integral from degree

$$

 t_0=A+\left\lceil\frac{d z_p+4As/\log p}{b_p-r}\right\rceil

$$

up by (E8). By (E12), $Q$ on that progression agrees modulo one with $C(S)\Delta_{V/q}^A R_I$. This uses the subtraction of the ordinary part in (7). By the two applications of (E9) the log cost of clearing this last expression is at most

$$

 A\log q+(t_0-1)\log p/(p-1)
 \ \le\ O(As)+J/2^{16}<J/100

$$

by $r<h$ and (9). Its magnitude on the run with the shifts trimmed is at most $3\xi\,2^{J/100+A}$. The consumed width is at most $L^6+AV=o(\Lambda)$. The same unit-end recurrence and survival argument in Appendix E §§3 and 5 proves absence of the nonidentity $p$-power terms. The tests over all bands therefore remove $R_I$ entirely.

**Cost of failures.** In a fixed final piece that only loses runs, remove a failing run by removing all runs in its class modulo $p^h$. Over all such failures at that prime fewer than $p^{2h/a}$ different labels can be charged, even with other removals interspersed.

Indeed, otherwise use one representative of each charged label. For a prefix $v$ of length $r\le h$ let $N_v$ count its representatives. Maximize $N_v p^{r/a}$ including the empty prefix. Here $N_v\ge p^{h/a}\ge 2^{s t_j}>d$, so $r<h$. Descendants at $w$ more digits each contain proportion at most $p^{-w/a}$. Order the $N_v$ representatives by successive digits, starting at the units end. Take the $d$ positions $\lfloor j'N_v/d\rfloor$ for $0\le j'<d$ in zero-based order. Any descendant contains at most $d p^{-w/a}+1$ selected starts, by contiguity. Counting how many **other** selected starts share each extra digit with a given one bounds the sum in (14) by

$$

 d\sum_{w\ge1}p^{-w/a} \le d z_p.

$$

At the first charge among the representatives in $v$, all those starts were still present. That run with prefix $v$ would pass (14). This contradiction proves the cost claim.

### 7. Making and maintaining the tests

Use also an independent level-zero partition in each regular block. Divide all its runs into collections each with a common coordinate $i=e+hy$ as in §5 and unit steps in $y$. Use $1+\lceil\log_2 d\rceil$ interpolation stages there. Start at $b=d$, halve rounding up until one and then take zero. For the halving use $6bU<bJ/4$ and the integer top unit-stride difference as in (E10) and the argument following it, and finally $6U<J/10$. Each terminal group has one polynomial. Require the integral binomial sums (E13). The integer lift and (E3) prove sufficiency with probability greater than $1/(2N^d)$.

For necessity start from any solution. Use the calls of Appendix E §7, starting with the whole interval at level $g$ and using (10) here for the labels. Now **all** levels in the outer interval, including internal nodes, have the same cutoff $\Lambda+1$. On entry with ambient length below this cutoff, split into at most $D_j$ full progressions by residue, all deferred. Deferred progressions are passed directly back with the other outputs, and restarted only in fresh outer intervals. In particular there are no internal children initiated by the short outputs of lower calls.

At level zero use Appendix E §§4 and 6, deferring runs shorter than $\Lambda+1$ initially and after cuts. Write $\delta=2^{J/4}/m$. Use $\theta=2^{-J/16}$ in (E14) to record the predictions on each removed part, with fewer than $2^{5J/16}$ literal exceptions per cut. A surviving terminal group matches the solution's moments there, hence satisfies (E13). Each positive level $j$ splits first by $T_j$ and calls level $j-1$ on every present label. Work on the retained runs from those calls with the tests in §§5–6. Moving a mask means removing **all** lower calls having that prefix or tuple of prefixes, literal and deferred parts included, and giving their original sites to a new internal node at the same level. Use the remaining sites of the mask if earlier moves overlap it. This requires the mask modulus to divide $T_j$. Then it also divides $D_j$, so each new residue still comes from only one old residue and the interval property is preserved. Use the natural coordinate after subtraction and division by the mask modulus. A projected node has its own collection, never inserted into the old tests.

Within a level $j$ collection, carry an accumulated residue modulo $G$, starting with $G=1$. At each stage first do a determinant grouping in $y$ as in Appendix E §4. In each group ask for (12) in the current scaled coordinate.

* If (12) succeeds, the group can be a piece for comparison, and we proceed within it to the next stage with the same accumulated residue. At the end of the stages perform §6. A failure at that last test moves the single label at $p^{h_{jp}}$.
* If (12) fails, assign each run a prime at which it fails as a reference. For each such prime there are fewer than $d$ possible labels of $z'_I$ modulo $p^{e_p}$. Indeed take the largest step valuation among the runs assigned to the prime. Failure at that depth bounds all their labels at once. Partition the group by these assignments and labels. Within each part extend the accumulated residue to modulus $G p^{e_p}$. This splitting alone does **not** move sites. If the new modulus has log below $W_j$, retry (12) in the part, still at the same stage without a new determinant grouping. Otherwise move this whole accumulated mask.

All the digits requested are available. At any test $\log G<W_j$ and $a s\le e_p\log p\le3a s$. Thus the modulus after an increment divides $T_j$ by (9)–(10), including at primes where the prefix has been extended previously. Also $p^{h_{jp}}\mid T_j$ for the final test. Every actual move has log modulus at least $W_j$ and at most $3W_j$. This bound also gives $G\le2^U$. All rows ever tested have cardinality at least $\Lambda$ by the rule at level zero. Hence every displayed step in the active coordinate is at most $m/\Lambda=2^U$, which explains the extra site in the construction. This affects the log loss at an outer restart by at most one.

Here are details on keeping the number of moves small. After deletions rebuild determinant groupings as in Appendix E §4, retesting all checks. Hold a digit split fixed while its parent persists. A passing reference test can change its witness freely, since no descendant test uses the identity of this witness. If it ceases to pass, discard the descendant checks there and perform its permanent split, extending the modulus. A newly built grouping starts fresh comparisons below it, retaining the prefix from above. Each grouping input can therefore have at most $1+d^2L$ successive determinant versions during its own lifetime, and each version at most $1+2d^2$ groups. The argument handles interlacing run hulls by the same Markov bound. At a fixed comparison input there is at most one continuation to the next stage before splitting, and at most $d\pi(Y_j)$ children of the permanent split. Even if a part is charged immediately, its removal only deletes whole runs from the other tests. For example one can form all parts first and process them in order, skipping emptied parts and updating ancestors before continuing.

Along an ancestry there are at most $t_j$ stages and $t_j$ digit extensions, since each adds at least $a s$ bits to the prefix. Count all versions of a determinant grouping as siblings, restarting descendants when it is rebuilt. The preceding branching bounds therefore give $2^{O(s t_j)}$ total instances, including every final piece ever created and every move on a comparison failure. During the lifetime of a final piece its runs only decrease, so §6 applies and gives at most $\pi(Y_j) 2^{6W_j/a}$ further moves per piece. The total number of projected children at this internal node is at most

$$

 2^{O(s t_j)}=2^{O(W_j/a)} .
 \tag{15}

$$

The grouping procedure terminates. There are only finitely many calls to remove at any node, and the same bounds control the intervening splits and rebuilds. By Appendix E §7 all successful lower tests remain intact on the calls ultimately kept. All comparisons use current sites as nodes.

### 8. Charging the moves

In one outer interval count the paths to internal nodes with a code. A projection costs $O(W_j/a)$ bits by (15), and reduces log ambient length by at least $W_j-1$. A descent to a lower level costs $\lceil\log T_j\rceil$ bits plus a constant. Allow two bits per step distinguishing the two kinds and stopping. These choices name children in the fixed construction from the solution. There is no need to reconstruct a chosen cut from a word unknown to the reader.

Summed over projections, $W_j$ costs at most $2U+\max W_j$ in total, allowing the last step to cross the cutoff. The level descents cost $O(L/a^2)$ in total by (11), since there is at most one at each band. Consequently the number of internal nodes is $2^{O(L/a^2)}$. At a stop, splitting by $D_j$ fits the same bound. The number of group records per node apart from individual run entries fits it by (15). At level zero the $O(s)$ determinant stages and polynomial cuts give $2^{O(s^2)}$ structural records by Appendix E §§4 and 6, counting each list of literal exceptions as one record for now. Listing memberships at the higher levels for each returned run is also within the bound. There are thus $2^{O(L/a^2)}$ structural records or outer children per outer node.

Each outer transition costs a log length decrease of at least $U-1$, hence depth $O(a)$. This gives $2^{O(L/a)}$ structural records overall. Terminal literal lists cost up to $2^J$ slots and cut exceptions up to $2^{5J/16}$ entries per cut. The field sizes at level zero are polynomial in $L$ by Appendix E §6. As in Appendix E §7 verify the supplied actual partitions, interpolation nodes, local tests, means, total coverage and global moments directly, using time polynomial in $L$ and the supplied length. Prefix lengths and bounds in (9) and (14) involve rational or integer computations only. The reader does not have to check the history of the splits or supply any shift polynomial. This proves (3). If the construction from any solution retained a nonempty regular block, every atom there would have probability at most $\exp(-\delta\Lambda)$, with $\delta\Lambda=2^{J/4-U}$. By §7 that block alone would give more than $\exp(2^{J/5})$ solutions for large $a$, keeping all other sites as in the original solution. Thus below that count the construction from every solution uses only literal parts. Splitting at exceptions gives the asserted progression partition.

For clarity about bounded input, the big-O estimates use absolute constants. Use the literal word for bounded $a$ and reject overlong lists before full parsing in the other regime. One very loose choice is literal below $a=2^{100}$ and a limit of $2^{2^{90}J}$ bits per initial interval otherwise. Here are bounds for these margins.

* $s\le L^{1/16}$, $B\le 2^{17}L/a^3$, $As\le B/128$, $W_j\le2a s^2$, $L/(2a)\le J\le L/a$. One may use $\pi(2^j)\le16\cdot 2^j/j$ by the central binomial bound in dyadic shells, and $\log V\le 16B$. For (11) use $\sum_{j\le g}(g-j+24)2^j/j\le 2^{10}B/g$ by splitting at $g/2$, and the weighted sum in §4 is at most $2^{14} a^2$ by summing $a$ consecutive shells at a time. This gives $\sum\log T_j\le2^{45}L/a^2$.
* For the mixed order estimate the first nonidentity maximum is at most $96d\log R/J$, so in the second estimate the contribution after division by $J/16$ from this bound is at most $2^{14} d\log^2 R/J^2$. At the third estimate use $\log p\log q\le\phi(p^u q^v)$ for the two prime bases. In §3 the logarithmic rounding error is at most $2^{10}\sqrt L\,s^{3/2}$ including the inversion. In (13) use $s\pi(B)\le 2^7 B$ and $d a s \pi(Y_j)\le 2^{22} H_j J/a$. These suffice for the displayed strict comparisons.
* In (15), $L^{20}$ bounds the product of the number of determinant versions, groups per version and immediate split choices inclusive of a continuation. At most $3t_j$ instances on a path through these tests suffice when consecutive extra digit splits are counted too. Allow $2^{128 W_j/a}$ moves. The path code then fits $2^{47} L/a^2$ bits. Including terminations, group listings and the $2^{O(s^2)}$ base records (at most $2^{128s^2}$), $2^{2^{52} L/a^2}$ structural records suffice per outer node. There are at most $2^{19}a$ outer levels. The bit limit absorbs this count, binary record references, rational fields and literal lists. In particular all polynomial factors here can use $L^{100}$ for the data of one entry with the conventions of Appendix E §7, with extra bits for references to the full list.

These constants are of theoretical use only.

### 9. Obstruction for arbitrary targets

We prove Theorem 2. Choose constants $0<\beta<1$ and $\mu<\lambda$ with $(1-\beta)\mu>\sigma$. Put $X=\mu\ln n$ and use the primes in $[\beta X,X]$, numbering $t$. Write $D$ for their product. By the prime number theorem, $t\sim(1-\beta)X/\ln X$ and $D=n^{(1-\beta)\mu+o(1)}$. At every such prime, and at two,

$$

 p^d>n^{p-1}
 \tag{16}

$$

eventually. Thus **any** two bit vectors with the same moments (1) have the same counts in each class at these primes. Indeed their difference polynomial is a multiple of $(z-1)^d$ and has coefficient norm at most $n$. At a primitive $p$th root a nonzero norm would be at least $p^d$ and at most $n^{p-1}$, the familiar [odd-power test applied to the difference](https://github.com/alext512/littlewood-polynomials/blob/v1.0.0/papers/minimum/least-length.md). Reduction on the cycle gives equal class differences and the total difference is zero.

At each prime in the interval take $m_p=\lfloor p/(32t)\rfloor$ disjoint pairs of different residues exchanged by $r\mapsto n-1-r$. Use a function $w_p$ taking $+1,-1$ respectively on the pairs and zero elsewhere. Define

$$

 u_i=(-1)^i+2\sum_p w_p(i\bmod p),\qquad x_i=1_{\{u_i>0\}} .
 \tag{17}

$$

The values are odd and reverse to their negatives, so the subset has size $n/2$. Take its moments as target. Every solution gives the same value of $\sum_i u_i x_i$ by (16). But the displayed vector uniquely maximizes that sum on all bit vectors.

Fix $\sigma<\tau<\min(1,(1-\beta)\mu)$. Call a site neutral if every $w_p$ vanishes there. At least $(1-2/32-o(1))n$ sites are neutral by a union bound. In any partition as in Theorem 2, pieces of cardinality below $n^{1-\tau}$ cover $o(n)$ sites. Consider a remaining piece containing a neutral site. Its step is at most $2 n^\tau$. Therefore at least a fixed proportion of the $t$ primes do not divide the step, by the size of $D$ and $\ln p\le\ln X$. Let $T$ be these primes. All other terms $w_p$ vanish identically on this piece.

On the piece, each single residue and each pair of residues at distinct primes in $T$ occur with uniform frequency up to a total error at most $X^2/n^{1-\tau}$ for any event on the single or pair. This follows by complete periods. For large $n$ each $m_p/p$ lies in $[1/(64t),1/(32t)]$. For either chosen sign the fraction with exactly one nonzero $w_p$ of that sign and no other nonzero term is at least

$$

 |T|\left(\frac1{64t}-\frac{2t}{(32t)^2}\right)
 - O(t^2 X^2/n^{1-\tau}) .

$$

Here we subtracted the ordered pair events in which another term was nonzero. This is bounded below by a positive constant. Those sites have the chosen sign in (17) whatever the parity. A constant bit makes errors on a positive proportion of the piece, for every such piece. Together they cover a positive fraction of the interval. This proves Theorem 2.

Even when one takes $n$ to be the actual least Littlewood length for a growing order $d$, the hypothesis of Theorem 2 holds for each $\lambda<1$ eventually by the [least length asymptotic, Paper II §§1–3](https://github.com/alext512/littlewood-polynomials/blob/v1.0.0/papers/minimum/least-length.md). Equation (17) prescribes its own higher moments. The example exploits the same prime norms as in the necessity test. It gives no lower bound for verification by other descriptions.

## Part D. A power saving for equal splits at every order

### 1. Statement

**Theorem.** There is an absolute $c>0$ with the following property. For positive $n,k$, the existence of

$$

 F(X)=\sum_{0\le i<n} f_i X^i,\qquad
 f_i\in\{-1,1\},\qquad (1-X)^k\mid F(X)
 \tag{1}

$$

has a deterministic verifier for yes answers costing $O(n^{1-c})$ bit operations after reading the input, including reading the certificate. One may require exact order, allow arbitrary signs, impose either fixed reflection or exclude both reflections. Each of these variants permits a polynomial number of prescribed sites in the bit length of $n$, with the polynomial fixed. Write $\sigma=1$ or $-1$ for a fixed reflection, meaning $f_{n-1-i}=\sigma f_i$.

More precisely, for each fixed request either there are at least $\exp(n^{1-c})$ words, or **every** solution is constant on the pieces of a partition into $O(n^{1-c})$ finite arithmetic progressions. Here and below a fixed finite set of exceptional lengths can be handled directly.

This is a test by arithmetic data, intervals of progressions and exceptions. It gives no matching bound on search time or on proving nonexistence. The gain is over the literal signs, including at the scale of the maximum order. For the prime scale compare Paper VI §§2–4 and 19. There is no inner-box or asymptotic sign-supply hypothesis. It does not decide the small case $(480,13)$. At orders $o((\log n)^2/\log\log n)$, Part C gives the stronger subpower cost even for prescribed moments. At the top scale there are general targets with unique solutions for which the progression conclusion here would be false, by Part C Theorem 2.

There are two new points.

* A small fixed fraction of the primes can still be handled by the progression tests at the top scale. For a comparison we charge many simultaneous failures together. For a phase outside that fraction we prove agreement of the entire nonordinary part on all remaining runs, even at different strides.
* The large primes left out of the steps have compulsory zero moments and a scale separated from the next power of $n$. Thus their arithmetic data can be replaced cheaply. We reserve a set obtained at a stronger interior test, and retest the other sites with a weaker one. This makes errors from cuts small compared with the space kept for the replacement. Without the second pass the first list of errors could itself use up that space.

### 2. Scales

All logs denoted by $\log$ are binary. Put $L=\lceil\log(2n)\rceil$, $s=\lceil\log(2L)\rceil$. Use $d=k$ for order at least $k$ and $d=k+1$ for exact order, specifying the nonzero moment in the latter case. We need only

$$

 d\le 4L^2/s .
 \tag{2}

$$

Indeed every odd prime with $p^k>n^{p-1}$ divides $n$ by (1), the norm and reduction modulo two as in Part A. For $k>4L^2/s-1$, this would include all odd primes up to $2L$ eventually, impossible by the prime number theorem. Odd lengths are rejected. Excluding both reflections reduces to prescribing two pairs, one agreeing and one disagreeing, with actual signs.

Use the fixed constants

$$

 a=2^{24},\quad \kappa=2^{-40},\quad \tau=2^{-150},\quad
 u=\tau^2,\quad \gamma=\tau^4,\quad \alpha=\tau^{10},\quad
 D=2^{14}/\tau.
 \tag{3}

$$

These are loose choices. All estimates are for sufficiently large $L$, with constants fixed. Set $B=2^g$ the least power of two at least $2^{20}L$ and

$$

 A=\lceil128d/L\rceil,\quad V=\operatorname{lcm}(1,\ldots,B),
 \qquad t_p=\frac{k\log p}{(p-1)L}.

$$

Among primes $p\le B$ put in $\mathcal S$ every $p\le\tau L$, and also those for which $t_p$ is within $\gamma$ of a **positive** integer. Include the equality cases in $\mathcal S$. All others form $\mathcal P$. In particular $p\in\mathcal P$ implies $p^2>B$ and

$$

 r_p=\lfloor t_p\rfloor,\qquad t_p\le r_p+1-\gamma,\qquad
 0\le r_p<D .
 \tag{4}

$$

For rational implementation compare integer powers after clearing the denominators. The choice at equality does not affect the estimates.

Write $Y_j=2^j$. The bands $j=1,\ldots,g$ contain the members of $\mathcal S$ in $(Y_j/2,Y_j]$. We record

$$

 \sum_{p\in\mathcal S}\log p\le 4\tau L,\qquad
 \sum_{j=1}^g (g-j+24)s\,\#\{\text{primes in band }j\}
      \le 2^{14}\tau L .
 \tag{5}

$$

For the initial interval use the prime number theorem and dyadic summation, noting $g-\lfloor\log(\tau L)\rfloor\le172$. For the other primes, take any subsequence with $ks/L^2\to x\in[0,4]$. Uniformly for $\tau L\le p\le B$, $t_p=xL/p+o(1)$. The possible limiting $p/L$ for an integer $m\ge1$ lie between $x/(m+\gamma)$ and $x/(m-\gamma)$, a finite union of total length at most $32\gamma$ over $m\le D$. Arbitrarily small fixed enlargements and the prime number theorem give (5), also when $x=0$. Empty bands can simply be kept.

### 3. Data to be verified

Use bits $(1+f_i)/2$. Partition the sites into literal parts and regular runs. A literal part is an interval of a progression with all bits given, or a constant bit with a sorted list of exceptions. Require disjointness and coverage. Regular runs are full finite progressions

$$

 i=z_I+m_I t,\quad 0\le t<l_I,\qquad m_I\le2^{3\kappa L},
 \qquad m_I l_I\ge n2^{-uL}
 \tag{6}

$$

with steps supported on $\mathcal S$. Require the given sparse prescriptions to be literal. Under reflection build on the first half, reflecting the entire partition and data, so all tests using the whole word see reflected runs too.

There is always a literal-only format. In the other format mark a union $H$ of regular runs with

$$

 |H|\ge n2^{-\alpha L}.
 \tag{7}

$$

Require real bit means $w_i$ on the regular part with

$$

 \delta\le w_i\le1-\delta,\qquad \delta=2^{-\lfloor\gamma L/3\rfloor}.
 \tag{8}

$$

Use the literal bits elsewhere. Use reflected or complemented means on the second half as required. Check the full word $W=\sum(2w_i-1)X^i$ for (1) and the additional nonzero coefficient at exact order. The tests use rational piecewise constant means with a correction of the form (34). There are structural tests on runs in §§6–8, and an integral moment test in §9, giving an integer bit lift $b_i$ on the regular part. It agrees in ordinary moments with $w_i$ separately on each final level-zero group of runs. Extend by the literal bits, respecting the same reflection on all sites, and put $F_b=\sum(2b_i-1)X^i$.

For each $p\in\mathcal P$ check the local congruence

$$

 W-F_b \equiv 2K(1-X)^d Q_p \pmod{\Phi_p^D},\qquad Q_p\in\mathbb Z[X].
 \tag{9}

$$

Here $K$ is a common denominator allowance certified in §5. For a prescribed reflection replace the right side by the sum of that expression and its $\sigma$-signed reversal in grade $n-1$. Use reduced representatives of degree below $\deg\Phi_p^D$ for $Q_p$. The factor multiplying $Q_p$ has small degree, so this is ordinary reversal with enough room. All data in (9) can be rationally checked by division. The distinction between the two forms matters in a Fourier argument on just half the sites.

### 4. A close phase

Take an ordinary real polynomial $P(i)$ of degree below $d$, centered modulo one on each regular run. In the case of reflection take $P(i)=P_0(i)+\sigma P_0(n-1-i)$ and use both halves. Suppose the sum of squares of these centered values on the independent regular sites is at most $2(1+d(d+2)L)/\delta$. Write $S$ for the unit shift, $\Delta_b=S^b-1$ and $\Delta=\Delta_1$.

The small-stencil argument of (E2) gives sup norm at most $\xi=2^{-L/10}$ by (6), (8). Extend as in Appendix E §2. In the local coordinate $t$ we have on all integers

$$

 f_I(i)+\sum_{p\le B}R_{I,p}(t)\equiv P(i)\pmod1 .
 \tag{10}

$$

Here $f_I$ is an ordinary polynomial of degree below $d$ (unrelated to the signs $f_i$). The extension equals the centered phase on the run. The terms of $R_{I,p}$ are powers of nonidentity roots of $p$-power order $e\le B$, times polynomials of degree below

$$

 a_e=\left\lfloor\frac{32d\log p}{L\phi(e)}\right\rfloor<A .
 \tag{11}

$$

An empty bound means no term. To verify (11) use Part C §2 with $J=L$ and the present length lower bound. The derivation from (E5)–(E7) requires only the stencil span, $\log^2 L=o(L)$ and, for the last mixed-order contradiction, $d/L^2=o(1)$. In detail the first two bounds for $\phi(e)$ times the multiplicity are $O(d\log L/L)$ and, at mixed orders, $O(d\log^2 L/L^2)$. At a mixed order the mixed neighbors contribute $O(d\log^3 L/L^2)=o(L)$, and the at most two prime-power neighbors contribute $O(d\phi(e)/L)=o(L\phi(e))$. This excludes it and gives (11) at the remaining orders. For $p\in\mathcal P$ only $e=p$ is possible and $a_p<D$.

We do **not** need $V$ smaller than a run. Every individual coefficient polynomial in (10), in local time on the entire real hull, has size at most $L^{C}\xi$ for an absolute $C$. Use the shifted orthonormal Legendre polynomials of degrees through $d+A$ on the hull rescaled to $[0,1]$, multiplied by each frequency including one. Their sup and first derivative are polynomial in $L$, by the Legendre bound and Markov. Different frequencies are separated by $\gg B^{-2}$ on the unit circle. By summation by parts and the rectangle rule the empirical Gram matrix differs entrywise from identity by $L^{O(1)}/l_I$. Its dimension is polynomial in $L$, so it has inverse norm at most two. This proves the bound, as in [VI §18](https://github.com/alext512/littlewood-polynomials/blob/v1.5.0/papers/arithmetic-test/arithmetic-test.md#18-padding-within-a-residue-class).

For each prime separately $\Delta^d R_{I,p}$ is integral. Indeed the whole sum has that property by (10), and the annihilators

$$

 U_p^*(X)=\prod_{j\ge1,\ p^j\le B}\Phi_{p^j}(X)^{a_{p^j}}

$$

for distinct bases are pairwise comaximal over the integers by the resultant in Appendix E §2. An integer polynomial in the shift projects onto each summand. For any sequence $R$ killed by $U_p^*(S)$ we have

$$

 \Delta^h R\text{ integral},\ h\ge1
 \ \Longrightarrow\
 p^{\sum_j a_{p^j}+\lfloor(h-1)/(p-1)\rfloor} R
 \text{ integral}.
 \tag{12}

$$

In $\Phi_{p^j}(1+X)/p$ the coefficients below degree $p-1$ are integral by reduction modulo $p$ before dividing. Each denominator divides $p$. Thus the inverse series of the normalized factors has valuation at least $-i/(p-1)$ in degree $i$. Use the truncated inverse as in (E9). The first loss in (12), in bits, satisfies

$$

 \sum_j a_{p^j}\log p
 \le 32(d/L)(\log p)^2 p/(p-1)^2=O(L/s).

$$

Hence $R_{I,p}$ takes rational values with only $p$-power denominators. In particular $P-f_I$ is rational in every coefficient by (10). The assertions on values persist under restriction to progressions with integer coordinates.

### 5. Agreement at primes not used for steps

The following argument uses **all** regular runs together, including the reflected runs if present. It applies to the nonliteral format. The auxiliary integer $K$ in (9) is specified by (16) below even if some character has no nonordinary components. For $p\in\mathcal P$, rewrite $R_{I,p}$ as $R^{\circ}_{I,p}(i)$ in the original coordinate, using the inverse of $m_I$ modulo $p$ on the root and ordinary division on the polynomial. We claim that

$$

 R^{\circ}_{I,p}=R_p\quad\text{independently of }I,
 \qquad K\Delta^d R_p\text{ is integer-valued}.
 \tag{13}

$$

If all components at primes in $\mathcal P$ are absent we have (13) immediately. Otherwise (11) gives $d\gg_\tau L^2/s$. In this case first prove that the coefficients of $f_I$ agree in degrees at least

$$

 h=\max(A,\lceil\tau d/2^{18}\rceil).

$$

If $h\ge d$ this holds. Otherwise suppose a difference has largest degree $v\ge h$ among all pairs. Set $b=v+1$. We bound the denominator of its leading coefficient. Use $\nu_p$ for the rational valuation, with $\nu_p(0)=+\infty$, and call rational values of nonnegative valuation $p$-integral.

We give details of the comparison because the observed slots can have very different step sizes. For any prime $p$ not in $\mathcal S$, use the following direct argument. By (10), $\Delta_{M V}^A(P-f_I)$ is integer-valued on the extended run for every positive multiple $M$ of $m_I$. Approximate $M=1$ and an arbitrary integer site by such multiples and progression sites modulo arbitrarily high powers of $p$. The expression is a rational polynomial in the stride parameter and site, so at $M=1$ it is $p$-integral everywhere. Subtract the expressions from the two runs and take $v-A$ more unit differences. This clears the leading denominator at these primes by $v! V^A$.

For $p\in\mathcal S$, take the lower median $e_p$ of $\nu_p(m_I)$ among sites in $H$, weighting runs by their site counts. Then

$$

 \sum_{p\in\mathcal S}e_p\log p\le6\kappa L.

$$

Among sites with depth at most $e_p$ choose $d$ distinct integers so that the largest valuation $D_p$ of a Lagrange denominator satisfies

$$

 \sum_{p\in\mathcal S} D_p\log p\ \le\ 100 d\alpha L .
 \tag{14}

$$

Here is the sampling argument. For independent uniform sites $x,y$ of $H$, set $C(x,y)=\prod_{p\in\mathcal S}p^{\nu_p(x-y)}$ for $x\ne y$, and set $C(x,x)=1$. For a fixed $x$, summing over divisors supported on $\mathcal S$ gives

$$

 \mathbb E_y C(x,y)^{1/2}
 \le 1+\frac{2n}{|H|}\prod_{p\in\mathcal S}(1-p^{-1/2})^{-1}.

$$

Indeed at most $2n/q$ other integers in the interval are congruent to $x$ modulo $q$. The product has log $O(\sqrt B)=o(L)$. Hence $\mathbb E\log C\le(2\alpha+o(1))L$. For each prime draw $2d$ different sites uniformly from its eligible half. The mean pair valuation is at most five times the unconditional mean with diagonal taken as zero. Choose a draw with sum over ordered distinct pairs at most the corresponding expectation, then keep the $d$ sites with least outgoing sums. This gives (14) by adding the individual bounds.

At these sites

$$

 Z_p=\Delta_{p^{e_p} V}^{b}(P-f_*)

$$

is $p$-integral, for any reference run $*$. Indeed with a stride multiplier $M$ divisible by the sampled step this is integer-valued there, since $b$ kills the ordinary differences. Approximate $p^{e_p}$ by such $M$ as before. Interpolate $Z_p$ on the $d$ sites. Its power coefficients have valuation at least $-D_p$. Undo the differences by (E8). For a stride $mV$ each inversion at degrees below $d+B$ costs at most $\nu_p(m)+6s/\log p$ digits, by $\log B\le 2s$ eventually. Thus the common coefficients of $P-f_I$ from degree $b$ up cost at most $D_p+b(e_p+6s/\log p)$ digits, also after integral translation.

For the other coefficients start with $(P-f_I)(z_I+m_I t)$ in $t$. Its $A$ differences of stride $V$ are integer-valued. Its coefficients of degrees from $A$ up therefore cost at most $\nu_p(d!)+6As/\log p$ by binomial expansion and the same inversion. In powers of $i-z_I$ at degrees from $A$ through $v$, add at most $b\nu_p(m_I)$. Combine with the common high part and translate back. The two-run denominator thus has log bounded by

$$

 \log(v!)+A\log V+\log(d!)+6As\,\pi(B)
 +12b s|\mathcal S|+12\kappa bL+\sum_{p\in\mathcal S}D_p\log p .
 \tag{15}

$$

Here $\pi$ counts primes. The first four terms together are $o(dL)$ since $\log V=O(L)$.

On the real side (6) and interpolation on each run bound the difference on $[0,n-1]$ by $2^{2duL}$ eventually for growing $d$. Take a top difference with stride $\lfloor n/(2v)\rfloor$ there. The leading coefficient has size at most $2^{2duL}(8v/n)^v$. Since $b\le2v$, (3), (5), (14) and $v\ge \tau d/2^{18}$ give a contradiction. For bounded $d$ the claim (13) is immediate from the absence of all nonordinary components by (11), and no ordinary comparison is needed. Equivalently in proving (13) work only where a prime in $\mathcal P$ can occur, which requires $d\gg_\tau L^2/s$.

Here are the additional denominator data in (9). Use the same medians $e_q$ for $q\in\mathcal S$. For each such $q$ supply $D$ distinct sites from the eligible half as in (14) with losses $E_q$ satisfying

$$

 K=\prod_{q\in\mathcal S} q^{E_q},\qquad \log K\le100D\alpha L .
 \tag{16}

$$

This follows by the same argument with $D$ in place of $d$. Unlike (14), which is only a proof, these sites and their integer pair valuations are checked. $K$ is coprime to every $p\in\mathcal P$.

Fix such a $p$. Each $R^{\circ}_{I,p}$ is a polynomial on each residue modulo $p$, of degree below $D$, rational by interpolation there. At an integral $i$ we can approach $(i-z_I)/m_I$ by integers in the $p$-adic sense, since $p\nmid m_I$. The same holds for any finite list of arguments, and for approximating a stride by multiples of $m_I$. Polynomials on fixed residues preserve such limits. In particular

$$

 R^{\circ}_{I,p}(i)\equiv (P-f_I)(i)\pmod{\mathbb Z_{(p)}},
 \qquad
 \Delta^d R^{\circ}_{I,p}(i)\in\mathbb Z_{(p)}.
 \tag{17}

$$

Here $\mathbb Z_{(p)}$ denotes $p$-integral rationals. For the first fact use (10) on the extended run and the denominators of the other components. For the second use $\Delta^d R_{I,p}$ integral, also with every positive integer stride in $t$, and approximate unit stride in $i$. Outside $p$ we must allow for division by $m_I$.

By (17) the difference of any pair of these components has $h$th differences $p$-integral. Apply (12) in $\mathbb Z_{(p)}$ to that difference in the original coordinate. The clearing loss in bits is at most

$$

 D\log p+h\log p/(p-1) < L/100 .

$$

For any other prime $q\notin\mathcal S$, the component itself is $q$-integral at every integer site. Indeed approximate that site modulo high powers of $q$ on its extended progression while fixing its label modulo $p$ by the Chinese remainder theorem.

Suppose two components differ. Take $v$ maximal over pairs and residue polynomials where a coefficient differs. Write $b=v+1\le D$. For any residue $r$ the terms above degree $v$ of its polynomial are common across runs. For $q\in\mathcal S$, take $b$ differences of stride $q^{e_q}$ of this polynomial, working with $r$ **frozen**. The resulting polynomial is $q$-integral at each of the $D$ supplied sites in (16), even if that site has a different residue modulo $p$. In fact the polynomial there can be taken from its own run, since the low-degree difference disappears. Replace the site and stride to arbitrarily high precision at $q$ by ones lying respectively on the run with residue $r$, and divisible by its step and $p$. The depth bound at $q$ allows this. Values on this part of the extended run have only $p$-power denominators.

Interpolation and inversion as above bound the common coefficients from degree $b$ up by loss $E_q+b(e_q+\log(2D)/\log q)$ in valuation. The coefficients up to $v$ in powers about an actual run site of residue $r$ cost at most $\nu_q(D!)+v\nu_q(m_I)$, by the binomial expansion on that progression of step $p m_I$. Translating back and taking a difference, the leading coefficient on a residue of maximal disagreement therefore has log denominator bounded by

$$

 L/100+\log K +12\kappa bL
 +b\pi(B)\log(2D)+O(\log(D!)).
 \tag{18}

$$

At primes outside $\mathcal S$ we used integer-valued interpolation after clearing the $p$ part, costing at most $D!$ in total in addition to the stated $p$ loss.

Yet by (6) and §4, extrapolating these degree-below-$D$ polynomials from each run to the original hull costs at most $L^{O(1)}2^{2uDL}$. Thus the leading coefficient of the difference has size at most $2^{-L/12}(8D/n)^v$, also for $v=0$. Since $\pi(B)=o(L)$, (18) is less than $(v+1)L/20$ eventually. This is impossible. The common component is $R_p$.

Finally each polynomial on a residue can be evaluated to $q$-integral precision at all the sites of (16) with no differences, by that same approximation on each site's run. Thus $K$ clears all its denominators at primes $q\in\mathcal S$. In combination with (17) and the other primes this proves (13). Under reflection the uniqueness of the exponential-polynomial extension gives $R_p(n-1-i)=\sigma R_p(i)$ by comparing the paired runs. Uniqueness follows already on the run since the sum of all recurrence orders is polynomial in $L$.

The small factor $K$ avoids a possible gap. Extending an individual progression polynomial in the original coordinate need not preserve its pure $p$-power denominator. Instead we arranged to pay for denominators at all step primes *simultaneously* from the density of $H$.

### 6. The primes in the steps

For these primes the claim is stronger. We arrange tests ensuring

$$

 R_{I,p}=0\quad(p\in\mathcal S)
 \tag{19}

$$

on every run. Here are the changes to Part C §§3–7. Take $J=L$, the present bands, $t_j=g-j+24$, $W_j=a s t_j$ and

$$

 H_j=\lceil LY_j/(2^{16}j)\rceil .

$$

Use $z_p,h_{jp},b_p,D_j,T_j$ from Part C (9)–(10), **only at members of $\mathcal S$**, with $D_0=1$. Thus with $u_p=\lfloor\log p\rfloor$,

$$

\begin{split}
 z_p&=2a/u_p\quad(u_p<a),\qquad z_p=2^{1-\lfloor u_p/a\rfloor}\quad(u_p\ge a),\\
 h_{jp}&=\lceil W_j/u_p\rceil,\quad b_p=4h_{j(p),p}+
 \left\lceil\frac{2^{16} d z_p (1+u_p)}{L(p-1)}\right\rceil,\\
 D_j&=\prod_{p\in\mathcal S,\ p\le Y_j}p^{b_p},
 \qquad T_j=(D_j/D_{j-1})\prod_{p\in\mathcal S,\ p\le Y_{j-1}}p^{4h_{jp}} .
\end{split}
 \tag{20}

$$

Here $j(p)$ is the band of $p$. We have

$$

 \log D_g\le \sum_j\log T_j\le\kappa L.
 \tag{21}

$$

Indeed $h_{jp}\log p\le 3as t_j$. For the repeated charges, (5) with the weight squared has upper bound $2^{25}\tau L$ instead of $2^{14}\tau L$ by the same dyadic summation. More explicitly, for $Y_j\le2\tau L$, $j\ge s/2$ use $\pi(Y_j)\le4Y_j/j$, and sum $(196+i)^2 2^{-i}$ downwards from the largest such band. Lower $j$ cost $o(L)$. The other primes in (5) have $t_j\le196$. The remaining term beyond the ceilings, summed in bits, is $O_a(d/L)=o(L)$ by the convergent sum of Part C §4, since $a$ is fixed.

Use the collection format of Part C §5. At each level $j$ partition the runs, independently between levels. A collection uses $i=e+cy$ and steps $M_I$ in $y$, with integer $c>0$, $y$ in an interval of at most $n$ consecutive nonnegative integers (use $0\le y<n$). Its steps are divisible by $D_j$, supported on its primes, with valuation exactly $b_p$ at primes of band $j$. Reversing all indices for mirrored collections works as well. Use $t_j$ successive interpolation stages with the same $4d$ bounds on integers throughout each group hull as in Part C. At each stage split a group into pieces, specifying the additional data below. The next grouping is separate on each piece.

Each piece has $G\ge1$ with $\log G<W_j$ and a common residue $r$ modulo $G$, with $G$ dividing all its steps. Use $y'=(y-r)/G$ and primes dividing $D_j$, with $p^{h_{jp}}$ dividing every step in $y'$. Instead of Part C (12), ask for a reference $*$ and $d$ starts in $y'$ for each such $p$ with

$$

\begin{split}
 \nu_p(M_I)&\le\nu_p(M_*),\qquad
 \text{distinct residues modulo }p^{h_{jp}},\\
 \sum_{p\mid D_j} B_p\log p&\le dY_j s^{5/6}/j ,
\end{split}
 \tag{22}

$$

where $B_p$ is the maximum valuation of their Lagrange denominators at $p$. For exact rational testing one may replace $s^{5/6}$ by its ceiling, and the log weights by $\lceil\log p\rceil$ both in this test and in the estimates used to make it.

We verify that $f_I$ agree in degrees from $H_j$ up in every final piece. Start with $b=\max(d,H_j)$ and replace $b$ by $b'=\max(H_j,\lceil b/2\rceil)$ at each stage. The real argument of Part C §5 with $U=5\kappa L$ bounds the polynomial difference on $[0,n-1]$ in $y$ by $2^{6bU}$. It uses the common derivative of degree $b$ on the input collection, extrapolation from each run and the interpolation nodes *before* splitting. Indeed by (6) each run has at least $n2^{-U}$ sites even in its own local index.

If the leading degree is $v\ge b'$, use (15) in $y'$ with $p\mid D_j$, with reference depth in place of median depth, and with (22) in place of (14). Use $b$ differences for the common high part. At all remaining primes steps in $y'$ are units, even if a prime belongs to another band. This gives

$$

 \log(v!)+A\log V+\log(d!)+6As\pi(B)
 +12b s|\mathcal S|+12\kappa bL+dY_j\lceil s^{5/6}\rceil/j .

$$

**One refinement is necessary here.** The $\log(d!)$ charge from the individual rows in (15) can be of order $L^2$. Replace it by $\log(b!)$ plus an additional common high-part bound as follows. In powers of $t$ on a row use $\Delta_V^A(P-f_I)$. The part coming from powers of degree $\ge b$ has valuation loss at most the common bound for that prime (integral translation, scaling and differences). Subtract it before applying integer-valued interpolation, now of degree below $b$. Undoing $A$ differences costs $6As/\log p$ digits in addition to that common bound and $\nu_p(b!)$. Thus a *single* common bound plus these losses covers all coefficients after translating back. The two step losses are as before. With this refinement the display is at most

$$

 12b s|\mathcal S|+12\kappa bL+o(bL)

$$

uniformly. Indeed $H_j\gg L Y_j/j$, $A\log V+6As\pi(B)=O(L^2/s+L)$, and $d s^{5/6}=o(L^2)$. Also $s|\mathcal S|\le 10\tau L$ eventually by (5) and the trivial bound below $\sqrt L$. As $\log G=o(L)$, the large-stride bound $2^{6bU}(8bG/n)^v$ contradicts the denominator estimate. This proves the claimed agreement by iteration since $d/H_j\le 2^{19}L/Y_j$.

In each final piece require Part C (14), unchanged, for every run and each prime of band $j$ in **$y$**, allowing a common prefix of length $r<h_{jp}$. We recall that the $d$ sample starts must agree with the given run on that prefix, be distinct modulo $p^{h_{jp}}$, and each lose at most $d z_p$ digits in its Lagrange denominator after the prefix is removed. Use the shift polynomial $C$ of Part C §3 with $H_j$ and $J=L$. Work in $y$, setting $q$ to the largest power of $p$ at most $B$. Form

$$

 Q=C(S_y^{M_I})(P-f_*),\qquad Y=\Delta_{qM_I}^{A}Q,
 \qquad v_I=C(S)R_{I,p}.
 \tag{23}

$$

All ordinary functions are composed with $i=e+cy$. The operator kills the differences $f_{I'}-f_*$, since it vanishes at one to order at least $H_j$. On row $I$ we have $Q\equiv v_I$ modulo $p$-integral rationals by (10). On every sampled progression $Y$ is $p$-integral. Indeed approximate $M_I$ by multiples of the sampled step in $y$, using equality of the depths in this band. Then the difference with $q$ kills the $p$ part and all other nonordinary parts are $p$-integral. This is the reason no long shift of size $V/q$ is needed.

Interpolation and inversion of the $A$ differences in the index of $I$, precisely as in Part C §6, make the coefficients of $Q$ there $p$-integral in degrees from

$$

 t_0=A+\left\lceil\frac{d z_p+6As/\log p}{b_p-r}\right\rceil

$$

up. Thus $\Delta^{t_0}v_I$ is integral, since it has only $p$-power denominators. By (12) the loss to clear $v_I$ is at most

$$

 O(L/s)+t_0\log p/(p-1)\le L/2^{16}+o(L).

$$

Here (20) handles $d z_p$, $b_p-r\ge3h_{jp}$ handles $6As$ and $A=O(1+L/s)$. But $C$ has log norm below $L/100$, degree below $L^6$, and $\|R_{I,p}\|_\infty\le L^{O(1)}\xi$ on the run. This gives more than $\deg U_p^*$ consecutive zeros. The unit-end recurrence, and survival of every nonidentity $p$-power root under $C$, prove (19).

### 7. Finding the comparison pieces

We must still show that (22) can be required. The former worst-case $d h_{jp}\log p$ paid at every prime would be excessive. We explain how to split a group of runs, collecting residues in $G$ as in Part C §7 until a whole mask is moved. A mask is a residue class in $y$ with modulus dividing $T_j$ and $D_j$. Its use in the construction is given in §8. The only required moves have log modulus from $W_j$ to $4W_j$.

At any comparison input take $G$ as already accumulated, initially one. For each run as potential reference and each $p\mid D_j$, the available starts are those with $\nu_p(M_I)$ at most its depth. Ignore duplicates modulo $p^{h_{jp}}$ in $y'$. Set

$$

 c_0=\lceil s^5\rceil,\qquad
 l_p=\begin{cases}
 \lceil s^{2/3}/\lfloor\log p\rfloor\rceil & \log p\le s^{1/3},\\
 1 & \log p>s^{1/3}.
 \end{cases}

$$

Call these two cases small and large, just in this section. Rounding the dividing threshold down using $\lfloor\log p\rfloor$ instead of $\log p$ changes nothing. A prefix of $l_p$ digits is rich if at least $d$ different available starts modulo $p^{h_{jp}}$ have that prefix. Say the reference is poor at $p$ if there are fewer than $c_0$ rich prefixes.

When it is not poor, distribute the $d$ selected starts as evenly as possible among $c_0$ rich prefixes. Each denominator loses at most

$$

 d(l_p-1)+(d/c_0)h_{jp}

$$

digits by splitting the other starts into those outside and inside its prefix. In bits this is $O(d s^{2/3})$ for small primes and $O_a(d/s^3)$ for large primes. A poor prime still costs at most $3dW_j$ bits if $d$ distinct starts are available. The following two conditions suffice for (22).

* All primes have $d$ starts available.
* No small prime is poor and at most $Y_j/s^5$ large primes are poor.

Use $\pi(Y_j)=O(Y_j/j)$ and $W_j=O_a(s^2)$ to sum these bounds, which leave strict room in (22).

If (22) fails, the following cover applies to **all** runs of this part. Skip any empty families in the following choices. At a fixed prime take the largest depth among references with fewer than $d$ starts. Those runs need fewer than $d$ labels of $h_{jp}$ digits. Next take the largest depth among poor references. At that depth at most $c_0$ rich prefixes cover the runs in them. All the other labels of poor runs there are covered by at most $d p^{l_p}$ labels of $h_{jp}$ digits. The use of largest depths works because availability is nested. Thus all the long-label cases at all primes together cost $2^{O(s)}$ masks, immediately moved after including the current $G$.

For a run poor at a small prime we can now use a rich prefix there. Split by one such prime and prefix, charging $\ge s^{2/3}$ bits of modulus with $O(s^{1/3}+\log s)$ bits of choice. If the cumulative cost is still below $W_j$, retry (22) in that part, otherwise move it. Assign overlaps in any fixed order.

The only remaining runs are poor at more than $Y_j/s^5$ large primes and belong to the short prefix lists at those primes. Use lists of distinct primes of length

$$

 m=\lceil 2W_j/s^{1/3}\rceil.

$$

Here $Y_j\ge2^{s^{1/3}}$, so $m=o(Y_j/s^5)$. A uniformly drawn ordered list without replacement among the large primes through $Y_j$ consists of poor primes of any given remaining run with probability at least $(2s^5)^{-m}$. With at most $n$ runs, the union bound gives a covering collection of $\lceil 3L(2s^5)^m\rceil$ lists. Stop each list as soon as the product, including $G$, has log at least $W_j$. At each listed prime there are at most $c_0$ short prefixes to use. This costs

$$

 2^{O(s)+O(m\log s)}=2^{O(s)+o(W_j)}

$$

masks, all moved. This use of many simultaneous failures avoids paying the name of a large prime for each short prefix on the path. The verifier only tests the resulting pieces.

All digits are available. Before a new assignment $\log G<W_j$, and an assignment uses at most $h_{jp}$ extra digits at each prime. The factor $4h_{jp}$ in (20) covers the whole mask including earlier assignments. When continuing within a part for a small-prime short split, the new value of $G$ is kept for later stages. Every run in the group lies wholly in its assigned label.

### 8. Calls and total mass discards

As in Part C §§7–8 and Appendix E §7, start at level $g$ on the whole interval or a half before mirroring. Each level $j>0$ first descends on all labels modulo $T_j$ to level $j-1$ in the consecutive coordinate of the progression. Lower calls return regular runs, literal parts and all their checks. At the current internal node use one collection of **just** the retained runs. On a move of a mask, take out all lower calls in that mask, including their other outputs, and pass their original sites into a new internal node at the same level, in the projected progression coordinate. A mask uses a divisor of $T_j$. Award overlaps to the first mask taking a label. Internal children make their own collections. Their results are not reintroduced in the current collection, which only loses whole runs. The equal depth and step conditions follow from $D_j\mid T_jD_{j-1}$ and the absence of the new primes in lower calls. At a failure of the final period test of Part C (14) used to establish (19), move just the offending class modulo $p^{h_{jp}}$ in the coordinate $y$.

Keep the determinant groupings and comparison pieces under deletions as in Part C §7. Here are bounds on this process.

* A determinant grouping can use at most $1+d^2L$ successive versions, each with at most $1+2d^2$ groups. This uses Appendix E §4, including the Markov argument when run hulls intersect. A changing reference has no effect on a descendant until (22) ceases to pass. Then discard the old descendant checks for that input and split permanently, moving masks and continuing only on the short branches of §7. Rebuild within a new version of any ancestor. A group can be covered and its move labels formed before processing the losses elsewhere. If interrupted by an ancestor restart the unused labels need not be processed.
* Along a history there are at most $t_j$ stages and $O(1+W_j/s^{2/3})$ continuing splits of §7. There are at most $L^{20}$ choices per stage including restarts and $2^{O(s^{1/3}+\log s)}$ per continuing split. Interleavings cost one bit per stage or split. The log cost for moves at a single comparison failure is at most $10s+o(W_j)$ by §7. At one fixed last piece the number of period moves is at most $\pi(Y_j)2^{6W_j/a}$ by Part C §6. Indeed the piece only loses runs, so one may take a representative per charged residue and use the densest-prefix argument there, looking at the earliest charge in the selected prefix. Changes of a reference or of interpolation nodes without changing the pieces require no new charge.
* Thus the total number of projected children at one internal node, and likewise the number of test instances there apart from memberships and polynomial data, is bounded by $2^{128 W_j/a+o(W_j)}\le 2^{W_j/8}$. This includes the $\log L$ cost of hitting many poor primes at once. All little-oh estimates here are uniform over $j\le g$. The operation terminates since a move removes whole lower calls, and the intervening comparisons truncate at the prefix limit.

Stop a path when the product of **projection** moduli first reaches $2^{\kappa L}$, excluding ordinary descents by the $T_j$. At a stop, split into the residues modulo the current $D_j$ and specify all their sites literally. These are allowed progressions. Indeed any input domain before prescribed bits are taken out is a union of whole residue classes in its interval for this $D_j$. A projection uses a divisor of it, and at a descent $D_j\mid T_jD_{j-1}$. These facts preserve that property in both operations. All ambient lengths just use the natural endpoints of the original interval. Ignore the polynomial list of prescribed sites until the base or a stop.

By (21) the total step including a last overshoot is at most $2^{3\kappa L}$, since $\max W_j=O_a(s^2)$. The number of internal nodes, even including the residue splitting at stops, is at most $2^{5\kappa L}$ eventually. To see this, encode descents by their residue labels and projections by their child numbers, with two extra bits per step and stopping. The total log charged for projections is at most $(\kappa L+4\max W_j)/8$ and their number is $O(\kappa L/s)$. Descents cost at most $\kappa L+O(s)$ and a last split at most $\kappa L$. The log expense per step of the extra two bits is absorbed by the given bound.

More importantly the **number of sites** at stops is at most $O(n2^{-\kappa L/2})$. Weight a path by the reciprocal of its step times the square root of the product of its projection moduli. A descent summed over all labels has relative weight one. All immediate projections together have relative weight at most $2^{-3W_j/8}$. At a given level sum the geometric series over successive projections before descent or stopping. The resulting product over levels is bounded since $\sum_j2^{-3W_j/8}=o(1)$. Stopping fractions may be bounded using the same product, by allowing the full formal descent thereafter with no more projections. Each stopped ambient progression contains at most twice $n$ divided by its step, which proves the assertion. This argument bounds even discarded branches when counting paths. For the actual output count only what survives.

### 9. Two passes at level zero

The remaining test of structure is the level-zero grouping of Part C §7 with unit stride in a cell coordinate $y$. Each cell has one original step $m$ and ambient interval. Use $1+\lceil\log d\rceil$ determinant stages, halving the degree bound rounding up until one and finally taking zero. After (13) and (19) all nonordinary components are common in the original coordinate. Hence on each extended cell the ordinary differences are integer-valued on the $y$ grid, by subtracting (10) between runs. The argument of Appendix E §4 gives agreement of the **entire** ordinary polynomial on each terminal group. In fact the common nonordinary sum has already canceled and the ordinary bound on the real run is at most $L^{O(1)}\xi$. The extrapolation cost at bound $b$ is at most $2^{30b\kappa L}$. Take the top unit-stride difference for positive degrees. At the last step use $2^{30\kappa L} L^{O(1)}\xi<1$. Check on each terminal group the moment equations

$$

 \sum_i (w_i-b_i)i^v=0\qquad (0\le v<d),
 \tag{24}

$$

where $b_i$ are signed-integer-valued **bit** substitutes, allowed to be negative or greater than one. There is one common $b$ for all primes.

Here is how to obtain the groups from a witness. A surviving level-zero cell before taking out prescribed sites is a full residue class within the original range (or the half used). Its site count is at least $n/(3m)$ for large $n$. Thus $\sum 1/m\le3$ over disjoint nonempty surviving cells for the half or whole construction. Set aside the prescribed sites. Apply Appendix E §§4 and 6 with the indicated number of grouping stages, retaining runs with $m l_I\ge n2^{-uL}$ and marking short ones literal. Work on the actual moments of the given bits. Use **two** box tests as follows.

**Pass 1.** For the first take distance $\delta_1=2^{-\lfloor 2\alpha L\rfloor}$ from the ends. A failed group gives a polynomial normalized to sup one there. Cut where its magnitude is at least $2^{-\alpha L}$, using its predicted bit with fewer than $2^{\alpha L}\delta_1$ times the **number of sites in the group** as errors. Keep the final successful runs for $H$.

**Pass 2.** On the pieces removed by these predictions before taking out the errors, start fresh, retaining actual sites and actual bits. Take distance $\delta_2=2^{-\lfloor\gamma L/4\rfloor}$ and cut level $2^{-\gamma L/8}$. Use these new predictions, now with at most $2^{\gamma L/8}\delta_2$ times the current group size as errors. Keep final successful runs separately from $H$. No second pass on already short runs is needed.

Round thresholds to dyadic powers if desired. Each pass uses the same lower span bound and its **own** level-zero grouping, with all retained runs taken together for the positive levels above. For both passes, a cut removes the indicated sites entirely. It costs a factor of at least two of the final group's determinant if the group survives, by interpolation as in (E14) and its proof. The number of groups ever formed per pass per cell is $2^{O(s^2)}$ by the stage bound of §8. Each cut adds $O(d+1)$ intervals, by the roots of a single polynomial at the cut levels and zero across **all** the runs of the group. Thus both passes use $2^{O(s^2)}$ intervals and cuts per cell. The sum of lengths of the sites seen in cuts is at most $n2^{O(s^2)}$ by summing first within each surviving cell. The number of sites made literal by the short-span rule is at most $n2^{-uL+O(s^2)}$ using $\sum1/m\le3$.

If the final $H$ fails (7), use the literal-only format. Give all those first-pass survivors literally, and go back to the **first** predictions for the other cut pieces, with their original exceptions. This uses at most $n2^{-\alpha L+o(L)}$ individual sites plus the stopped and short lists. Otherwise use the second predictions. Counting stops, short lists, prescriptions and errors, outside the regular runs the word consists of at most $2^{6\kappa L}$ constant progression pieces with at most

$$

 n2^{-\gamma L/8+o(L)}
 \tag{25}

$$

exceptional or separately listed sites. Assign the actual literal signs there. In the case of reflection mirror all choices. Positive-level tests on the union of the two kinds of survivors have already been included in the return-and-removal procedure of §8. In particular these estimates concern just the final surviving lower calls. Neither earlier strong witnesses nor marked sites are protected from a move.

For necessity take initial bit means $w^0$ from the successful boxes, matching the original bit moments on their terminal groups, with the respective margins $\delta_1,\delta_2$. They can be taken piecewise constant with polynomially many pieces in $L$ per run by the vertex argument of Appendix E §6. To obtain $b$ match the original bits even more closely. On each regular run separately, divide their bit polynomial in its local index by

$$

 (X-1)^d\prod_{p\in\mathcal P}\Phi_p^D
 \tag{26}

$$

and take the integer remainder there. This uses only polynomially many initial slots in $L$. The coefficients have polynomial bit sizes since all roots have modulus one, by the elementary division bound in [VI §25](https://github.com/alext512/littlewood-polynomials/blob/v1.5.0/papers/arithmetic-test/arithmetic-test.md#25-how-to-perform-the-test). In the original coordinate substitution of $X^{m_I}$ preserves the divisibilities, because no $p\in\mathcal P$ divides a step. Thus this choice gives (24), and $F_b\equiv F\bmod\Phi_p^D$ for every $p\in\mathcal P$. In the reflected setting take the reflected or complemented lift on mates. The verifier only needs (24), (9) and the literal convention. It can use the format of a constant background with a polynomial list of nonconstant entries per run.

### 10. Replacement at unused primes

We make (9) hold by modifying the initial means **only** on $H$. This is where the target (1) matters. For a polynomial $F$ as in (1), $p\in\mathcal P$, write $r=r_p$. Then

$$

 \Phi_p^r\mid F .
 \tag{27}

$$

In fact, if the first nonzero Taylor coefficient at a primitive $p$th root occurs at degree $j<r$, it is a nonzero algebraic integer divisible there by $(1-X)^k$ evaluated at that root. Indeed divide $F$ by $\Phi_p^j$ first. The quotient is integral and still contains $(1-X)^k$, and the Taylor coefficient equals its value times the $j$th power of the cyclotomic derivative. At all conjugates the Taylor coefficient's absolute value is at most $n^{j+1}$. This contradicts $p^k>n^{r(p-1)}$ by (4). This is the norm argument of VI §4. In particular (27) holds for the $F_b$ just constructed by its congruence to the original word, since $r<D$. We use only $d=k$ or $k+1$.

In the integer ring modulo $\Phi_p^D$, the ideal generated by $(1-X)^d$ contains

$$

 P_p=p^{\lceil d/(p-1)\rceil+D}.

$$

Indeed $(1-X)^{p-1}$ divides $p$ modulo $\Phi_p$, by the product of the conjugate differences at a primitive root. Write $p$ as a sum of the two ideal terms and expand the indicated power. Each term has at least $D$ factors of $\Phi_p$ or enough factors of $1-X$.

Reduce $F_b/\Phi_p^r$ modulo $\Phi_p^{D-r}$, then reduce coefficients to centered representatives modulo $4K P_p$, obtaining a polynomial $C_p$. Use the desired signed remainder

$$

 B_p^*=\Phi_p^r C_p\pmod{\Phi_p^D}.
 \tag{28}

$$

With reflection take its average with the $\sigma$-signed reversal in grade $n-1$, denoting this new remainder by the same symbol. The unrestricted difference from $F_b$ is a multiple of $4K P_p$ in the quotient. Since $F_b$ has the required symmetry in the folded case, *both* prescriptions have exactly the form required by (9), including the factor two there. This is a separate operation at each prime. In particular even at exact order we do not need $F_b$ to have $D$ forced zeros at a prime dividing the length.

Use the linear coordinates of a signed word $A(X)=\sum A_i X^i$

$$

 \mathcal L_{\zeta,j}(A)=\frac1n\sum_{i<n} A_i\zeta^i(i/n)^j,
 \qquad 0\le j<D,\quad \operatorname{ord}(\zeta)=p\in\mathcal P .
 \tag{29}

$$

They specify exactly its remainders modulo the indicated $\Phi_p^D$, by triangular change of derivative basis. On (28) they vanish for $j<r$. At all other degrees their size is bounded by

$$

 L^{O_D(1)}K P_p n^{-1-r}\le 2^{-\gamma L+100D\alpha L+o(L)} .
 \tag{30}

$$

Indeed before reflection use the short representative of (28), of degree $O_D(B)$ and coefficient norm at most $L^{O_D(1)} K P_p$. Here $\log P_p\le t_p L+O_D(s)$. Reflection only uses the inverted phases and lower degrees with bounded factors.

Now take $W^0=\sum (2w_i^0-1)X^i$ including literals. Its entries in (29) have size at most

$$

 2^{-\gamma L/8+o(L)} .
 \tag{31}

$$

The exceptions in (25) allow that much directly. On every constant piece of a progression the unnormalized sum costs $O(p)$ by summation by parts since the step is a unit modulo $p$. There are at most $2^{6\kappa L}$ such pieces up to factors subpower in $n$. Thus the full discrepancy in (29) is at most (31), uniformly in $p,j$.

### 11. Correction on the reserved sites

On $H$ take functions $\zeta^i(i/n)^j$ as in (29), projecting off ordinary polynomials of degree below $d$ **separately on each run**. Project using unweighted least squares. The projected residuals span corrections to $W^0$ that preserve (24). We claim their Hermitian Gram matrix, with sums divided by $n$, has smallest eigenvalue at least

$$

 2^{-4D\alpha L}.
 \tag{32}

$$

Before projection the equal-frequency diagonal blocks are identical polynomial Gram matrices on $H$. Let $m=|H|$. For any polynomial of degree $<D$ with power coefficient vector of Euclidean norm one, at least $m/2$ of these sites have magnitude at most $(2/m)$ to the half power times the Euclidean norm of its value vector on $H$. From them greedily select $D$ points at spacings at least $m/(8D)$ in the original indices. Lagrange interpolation in $i/n$ bounds each coefficient by a constant depending on $D$ times $(n/m)^{D-1}$ times that magnitude. Thus the diagonal blocks have eigenvalues at least $c_D(m/n)^{2D-1}$ for $c_D>0$ depending only on $D$. Entries of other blocks cost $2^{-L+6\kappa L+o(L)}$ by summation by parts on the runs, since their step is coprime to both frequencies.

The part subtracted on each run from each column has sup norm at most $L^{O(1)}/l_I$. Indeed use ordinary Legendre polynomials of degrees $0,\ldots,d-1$ on that run in affine coordinates, normalized to value one at the right endpoint. Their empirical Gram matrix differs from the diagonal with entries $1/(2j+1)$ by $L^{O(1)}/l_I$, as in §4. Their scalar products with each column divided by $l_I$ cost at most $L^{O(1)}/l_I$ by summation by parts. The same bound with a changed power applies to the sum of absolute projection coefficients. Thus projection changes the Gram entries by at most $2^{-L+6\kappa L+o(L)}$. There are only polynomially many columns in $L$, proving (32).

Because the correction lies in the perpendicular space, pairing it with the original columns gives the same results as pairing it with their residuals. Use the inverse Gram matrix and (30)–(32) to correct all coordinates exactly. The sum of absolute coefficients is at most

$$

 2^{-\gamma L/8+4D\alpha L+o(L)}<2^{-3\alpha L}.
 \tag{33}

$$

The same strict upper bound holds after polynomial factors. All data respect conjugation and we use a real correction. With reflection average with the prescribed signed reflection. This preserves the desired data, every run's zero changes in ordinary moments, and the bound. Converting back to bits costs just a factor $1/2$. This gives the required means and enough room for the direct check of (8).

For clarity about **rational verification**, allow an addition on each marked run to the initial piecewise constant bit means of the form

$$

 \sum_{p\in\mathcal P}\sum_{a'=0}^{p-1}\sum_{j<D}
 c_{I,p,a',j}\,1_{i\equiv a'\bmod p}(i/n)^j
 +\sum_{j<d} b'_{I,j}\,\mathrm{P}_j(2t/(l_I-1)-1) ,
 \tag{34}

$$

where $\mathrm{P}_j$ is the usual Legendre polynomial with $\mathrm{P}_j(1)=1$. Require the sum of absolute coefficients on each run at most $\delta_1/2$. Each basis function has sup norm at most one. Replacing a phase by residue indicators costs only a polynomial factor in (33), and signed reversal costs a constant depending on $D$ in the power basis and preserves the Legendre bounds. Thus this format suffices. Require initial distances $\delta_1,\delta_2$ as appropriate, and specify reflection by mirroring. The real solvability just shown implies rational solvability of the linear system in these coefficients. The size estimate is given in §13. No algebraic numerical approximations enter verification.

### 12. Soundness without a supplied sign word

Use the regular sites only, independent on the first half under reflection. Randomize their bits with the given final means. Ask for the ordinary bit moments through degree $d-1$ of $b$, on the whole word including the literals. These are also the means' moments by (24). They are integers even when $b_i$ are large. With fixed reflection, complementary bits add a constant and subtract the mate's linear contribution.

Apply the finite Fourier test of Appendix E §1 with modulus $2^{(d+2)L}$. It exceeds any possible difference between random moments and their targets by (24) and the bounded means. A character is given by the polynomial with the displayed modulus as denominator, with the mate's contribution added with sign $\sigma$ when imposed. Let $a_i$ be the centered phase. As in that argument, total variance-weighted squared phase above $1+d(d+2)L$ costs less than $1/2$ summed over all characters. All remaining characters meet the hypothesis of §4 by (8). For those, (13), (19) and the last grouping give

$$

 \sum_{\text{independent regular }i} a_i(w_i-b_i)
 \in\mathbb Z .
 \tag{35}

$$

Indeed the ordinary part cancels by (24) separately on each group of the independent runs. For each nonordinary component $R_p$, extend the sum to all regular sites first. On the full word its contribution is one half of the pairing with $W-F_b$, because $w_i=b_i$ on literals. Pairing with a multiple of $\Phi_p^D$ gives zero by the recurrence of $R_p$. By (9) and (13) the remaining result is integral in the unrestricted case. With reflection the term and its signed reversal give **equal** integers by (13) and $R_p(n-1-i)=\sigma R_p(i)$. Hence the full contribution is even and the independent half integral. This is why the arithmetic test was arranged in the form (9).

We may therefore replace the character term by its exactly centered product. The cubic estimate of (E3) makes its real part positive. The character zero contributes one and the large-energy estimate gives total probability at least

$$

 2^{-1-d(d+2)L}.

$$

Every outcome counted has the required order, including its nonzero moment if requested, and satisfies the prescribed bits and any imposed or excluded reflections. The probability of any individual outcome on the independent sites is at most $\exp(-\delta_1|H|/4)$. Thus this branch alone gives at least $\exp(n^{1-4\alpha})$ distinct words eventually. This is a theorem for the ordinary moments. The resulting bits need not keep the auxiliary remainders or group data.

### 13. Bit cost and quantifiers

Here are details making the savings simultaneous. In the literal-only branch from §9 break at each listed exception and each individual listed site. The number of constant progressions is at most $n2^{-\alpha L+o(L)}$. This counts pieces for the sparse-fiber conclusion. Verification of disjointness uses the compressed description. Use the progression pieces **before** breaking them, with sorted exceptions and raw bit strings as specified. In both formats one can use at most $n2^{-\alpha L/2}$ individual entries, with $2^{10\kappa L}$ other structural records. This follows from §8, the $2^{O(s^2)}$ cost per cell in §9, and the same bound on numbers of group tests per node in addition to run memberships. A run needs only a polynomial number of levels and stages in $L$, and all the sample sets and interpolation data per incidence are polynomial in $L$. This estimate is for surviving checks, without the history of the construction.

For (26) each integer has polynomial bit size, and for (9) the same holds for the $Q_p$. For the latter, the inverse of $(1-X)^d$ on the local rational quotient is given by a linear system of polynomial dimension in $L$ with integer entries of polynomial bit length and nonzero determinant. The integral representatives exist by §10. In the reflected case use the single correction before adding its mate. Initial means can use the vertex bounds of Appendix E §6. To bound fields in (34), the number of variables and constraints, including auxiliary absolute values, can be limited to $2^{12\kappa L}$. Use rational remainder coordinates and clear the denominators of the initial means. Every row then has integer entries of at most $2^{15\kappa L}$ bits. Existence of a bounded feasible vertex and Cramer's rule allow $2^{30\kappa L}$ bits per field. For example $L^{100}$ bits per scalar in the preliminary data suffice for large $L$, before the system for (34). All estimates take $D$ fixed.

Check coverage by pairwise progression intersection and total cardinality, before reading individual exceptions. Use arithmetic on the supplied lengths to reject incorrect counts, verify the sorted labels within a progression, and check prescriptions there or by marked singleton pieces. On literal sites sum the necessary contributions once as integers, including any needed remainders. Do not compare each exceptional position against a long list or multiply by long rational denominators per position. The literal lists cost $n2^{-\alpha L/2}L^{O(1)}$ time. For compatibility with a prescribed reflection use the first half plus its implicit mirror. On regular and constant pieces, all polynomial sums on progressions use binomial summation as in Appendix E §7. In summing (34) against a periodic or remainder test one need split only at one input prime and one test prime at a time. Indeed modulo $\Phi_p^D$ one can expand $X^i=X^r(1+(X^p-1))^{(i-r)/p}$ through degree $D-1$ on $i\equiv r\bmod p$. Legendre polynomials have rational coefficients of polynomial bit size. The interpolation bounds on integer hulls are tested by the polynomial inequalities of Appendix E §4. Medians use the run lengths, and the other structural tests are on the given data.

Thus even $2^{1000\kappa L}$ time suffices for the structural and rational work. For instance use pairwise and list tests, expand the polynomial summands separately, then clear by the product of the supplied denominators and of the denominators of the elementary summands. With $2^{12\kappa L}$ basic entries and $2^{30\kappa L}$ bits per field, even forming all triples of entries with polynomially many terms in $L$ per triple and common denominators over this list stays within $2^{100\kappa L}$ bits per aggregate. School arithmetic suffices. For (34) use coefficient absolute values and verify the equations, with no numerical Gram computation in the verifier.

All parameter comparisons involving fractional powers can be made with integer powers or ceilings, taking ceilings of log weights in upper tests such as (16), (22), with slack in the existence bounds. In (16) one can equivalently test the product $K$ itself. The criterion takes the literal sign test for a fixed sufficiently large finite initial range. The theorem gives existence of a verifier without an explicit switching point. These estimates allow $c=\alpha/10$ in the verifier bound. We next justify the same exponent for the alternative about the number of words.

#### A second choice of the initial means

For a fixed request let $Z>0$ count its solutions. We show that **every** solution, including in the case (7), is constant on at most

$$

 O\big(n2^{-\alpha L/2}+\ln Z\big)
 \tag{36}

$$

progression pieces. This gives the stated alternative for $c=\alpha/10$.

Apply necessity separately to any given solution $x$ in bits. If its nonzero moment or a pair of violations is chosen in the certificate, the event with those extra data is a subset of the original request counted by $Z$. The literal-only case already suffices. Otherwise fix all the groups from its construction. On just the independent regular sites, separately in each terminal level-zero group, let $A$ consist of the rows of ordinary moments in (24). Write $T$ for the sum over groups of the maxima

$$

 \max\left\{\sum_i \min(q_i,1-q_i):\ 0\le q_i\le1,\quad Aq=Ax\right\}.
 \tag{37}

$$

We use this program twice. These are existence arguments with no extra fields for the verifier.

**Bounding the pieces.** For an upper bound on the number of pieces use a minimizing dual row $z$ in the span of $A$ on each group. By finite linear programming duality the maximum in (37) equals

$$

 \sum_i \left[z_i x_i+\max_{0\le b\le1}\{\min(b,1-b)-z_i b\}\right].

$$

Every term is nonnegative by taking $b=x_i$. Predict $1$ where $z_i<0$ and $0$ elsewhere. A mistake costs at least $1/2$ by taking $b=1/2$, including at ties. The row is polynomial of degree below $d$, so it has at most $O(d+1)$ constant prediction intervals on each run. Include the identically zero case and isolate zeros when needed. Thus at most $2T$ exceptions are needed on the independent regular sites. Splitting at exceptions, mirroring if required, and keeping the literal parts of (25) shows that the piece count is $O(n2^{-\alpha L/2}+T)$.

**Bounding the optimum.** To bound $T$ by the log count up to a polynomial in $L$, take a maximizing $q$ with $O(d+1)$ constant pieces per run. Here are details for ties. Introduce $0\le t_i\le q_i,1-q_i$ and maximize $\sum t_i$ first, then $\sum i^d q_i$. This can be obtained by giving the second objective a sufficiently small positive coefficient $\varepsilon$ by finiteness of the vertices. Dualizing the equalities shows that $q_i$ maximizes $\min(b,1-b)+(\varepsilon i^d-z_i)b$ for some polynomial $z$ of degree below $d$. Off the roots of $\varepsilon i^d-z_i=\pm1$ the maximizer is one of $0,1/2,1$ fixed on each interval. At most $2d$ ties occur. Neither rationality nor a numerical lower bound on $\varepsilon$ is needed here.

Use $(w^0+q)/2$ in place of $w^0$ on all regular sites before the correction, with the corresponding mirror on dependent sites. Keep literals unchanged. This preserves (24) and retains at least half the respective margins. Estimate (31) still holds since the new pieces have the same polynomial cost. Use §§10–11 again with the same $b_i$, $H$ and $K$. Estimate (33) makes the change in each bit on $H$ at most $\delta_1/4$ eventually. Thus (8) holds and the final distance to the nearer end at each independent site is at least $\min(q_i,1-q_i)/2$. Indeed before correction it is at least this plus half the initial margin there. The Fourier proof of §12 requires only (8), (9), (24), the ordinary targets and the structural checks, so it applies to these real means. No new certificate size bound is needed. The probability of any single assignment is at most $\exp(-T/2)$, whereas the requested event has probability at least $2^{-1-d(d+2)L}$. It follows that

$$

 T\le 2\ln Z+2(1+d(d+2)L)\ln 2.

$$

This proves (36). The proof uses the sum of the **unweighted** maxima. Using only the guaranteed margin on the marked sites in §12 does not give the common exponent.

## Appendix E. Local arguments for the two verifiers

We give the common arguments in the order they enter the proof. A run is a finite increasing arithmetic progression. Its local index starts at zero. A regular site carries a bit mean strictly between zero and one. The integer vector used for centering may have entries outside that interval. Its role is to give the correct moments and allow exact changes of representatives modulo one.

### 1. Fourier inversion and small phases

Use binary logs, $d\le L^2$, $n\le2^L$ and the parameters of Part C or D. Put $J=L$ when applying this appendix to Part D. Take independent bits $x_i$ of means $w_i$ on the independent regular sites. Subtract an integer lift $H_i$ whose requested moments are the target after literal contributions are removed. A reflected pair is counted once, with its dependent entry reflected or complemented in both vectors. With a complement, subtraction cancels the constant and negates the difference.

Use $N=2^{(d+2)L}$. The target equals the bounded mean moments, so the modulus exceeds any possible difference from the target. For a character indexed by $c_0,\ldots,c_{d-1}$ modulo $N$ put $P_0(i)=N^{-1}\sum_{j<d}c_j i^j$. Use $P=P_0$ without reflection and $P(i)=P_0(i)+\sigma P_0(n-1-i)$ with it. Finite character orthogonality gives the probability of equality as the average of

$$

 \mathbb E\exp\left(2\pi\mathrm i\sum_i P(i)(x_i-H_i)\right)
 \tag{E1}

$$

over these $N^d$ choices. Write $a(i)\in[-1/2,1/2)$ for the centered representative of $P(i)$ modulo one, and put

$$

 E=\sum_i w_i(1-w_i)a(i)^2,\qquad E_0=1+d\log N .

$$

Each squared factor magnitude in (E1) is $1-4w_i(1-w_i)\sin^2(\pi a(i))$. The product magnitude is at most $\exp(-8E)$. All terms with $E>E_0$ have total magnitude less than $1/2$ before averaging.

Otherwise on each run of length $m'$ with means in $[\delta,1-\delta]$ we have $\sum a(i)^2\le2E_0/\delta$. The same bound holds on a reflected run by the symmetry of the distances to integers.

**An integer stencil.** Write $S$ for the forward shift and $\Delta_b=S^b-1$ on sequences, with $\Delta=\Delta_1$. Put $R=L^{12}$. There is an integer polynomial $C$ of degree at most $R$, with unit ends and coefficients in $\{-1,0,1\}$, having a zero of order at least $d$ at one. Compare subsets of $\{0,\ldots,R\}$ by their sums of powers through degree $d-1$. There are at most $(R+2)^{d(d+1)}<2^{R+1}$ lists by $d\le L^2$. Subtract the indicators of two different sets giving the same list and remove the initial zero coefficients.

At any site apply $C$ in the longer direction in local time at strides from one through $\lfloor(m'-1)/(2R)\rfloor$. The expression with its coefficients is integral by the degree of $P$. The initial coefficient has magnitude one. Thus $|a(i)|$, the distance to an integer, is at most the sum of the other magnitudes for each stride. Square by Cauchy's inequality and add over strides. Each other site can occur at most $R$ times. For $m'\gg R$ as here,

$$

 \max_{i\text{ in run}} |a(i)|^2
 \le\frac{8R^3 E_0}{m'\delta}\le 2^{-J/5}.
 \tag{E2}

$$

The last comparison uses (6) in Part C or (6) and (8) in Part D.

**The centering step.** The remaining task is to prove that $\sum_i a(i)(w_i-H_i)$ is integral. First replace $P$ by $a$ using integrality of $x_i-H_i$. Once the remaining task is done, (E1) becomes

$$

 \prod_i \mathbb E\exp(2\pi\mathrm i\,a(i)(x_i-w_i)).
 \tag{E3}

$$

Each factor has real part at least $1/2$ for large $L$. Centering and the cubic sine error bound the imaginary part by $60w_i(1-w_i)|a(i)|^3$. Thus the sum of the absolute arguments is at most $120E_0\,2^{-J/10}<1$. Every product (E3) has positive real part, and the zero character contributes one. The probability of equality exceeds $1/(2N^d)$.

### 2. Recurrence, orders and their multiplicities

On one run $i=z+Mj$, with local index $j$ in the interval $I$, write $a_j=P(z+Mj)+g_j$ with $g_j$ integral. The run has length at least $2^{J-J/16}$ for large $L$ in both uses. Let $\xi=2^{-J/10}$. On the run, $C(S^b)a$ is integral wherever it fits and $b\ge1$. It is zero there since $(R+1)2^{-J/10}<1$. Extend $a$ in both directions by $C(S)a=0$. The extension of $g$ is integral since the ordinary polynomial satisfies that recurrence as well. Each $C(S^b)a$ with $1\le b\le R+1$ satisfies this recurrence and is zero on $R$ consecutive sites, hence identically zero. Indeed $|I|>(R+1)^3$.

All common roots of $C(X^b)$ over these $b$ have order at most $R$, since a power repeats among the first $R+1$ powers. The polynomial greatest common divisor in the shift therefore gives

$$

 g_j=\sum_{e\le R}\ \sum_{\zeta\ \mathrm{primitive\ of\ order}\ e}
                 \zeta^j P_\zeta(j).
\tag{E4}

$$

This uses only the decomposition into relatively prime shift factors. On the factor $(S-\zeta)^a$ dividing by $\zeta^j$ gives a sequence killed by $\Delta^a$, hence a polynomial of degree below $a$. The unique coefficients in (E4) lie in the common cyclotomic field by solving the system on consecutive sites. Conjugate roots have conjugate coefficients since $g$ is integral.

Let $a_e$ be the degree plus one at order $e$, zero if absent. Increase $a_1$ to at least $d$. All multiplicities are at most $R$.

Consider $a_e>0$ except for $e=1$ with $a_1=d$. Put $t=a_e-1$ and let $\beta_\zeta$ be $t!$ times the leading coefficient. This coefficient is unchanged on passing to $a_j$.

For each $1\le b\le R$, average the shifts from zero to $eb-1$ with weights $\zeta^{-i}/(eb)$ at shift $i$, repeating each average $R$ times. At any frequency of order $b$ other than $\zeta$, that average lowers the degree until the term disappears. At $\zeta$ the leading coefficient survives. The length consumed is at most $R^4$ and the sup norm cannot increase. Divide out $\zeta^j$ and for $t>0$ take $t$ differences at stride $\lfloor |I|/(2t)\rfloor$. At every conjugate,

$$

 |\beta_\zeta|\le 2^{-J/10}
       \left(6\max(1,t)/|I|\right)^t .
\tag{E5}

$$

Let $\Phi_e$ denote the cyclotomic polynomial, with $\Phi_1=X-1$. Apply the product of the $\Phi_b(S)^{a_b}$ with one $S-\zeta$ factor removed to $g$ at zero. This proves that

$$

 \zeta^t\beta_\zeta\Phi'_e(\zeta)^{a_e}
                 \prod_{b\ne e}\Phi_b(\zeta)^{a_b}
\tag{E6}

$$

is a nonzero algebraic integer. Here $(S-\zeta)^t$ extracts the factorial and the power $\zeta^t$. Also $\Phi'_e(\zeta)$ divides $e\zeta^{e-1}$ in the algebraic integers.

For clarity, the resultant used in taking the norm of (E6) is as follows (see also [Louboutin](https://publi.math.unideb.hu/paper/348/download/10_5486_PMD_1997_1721.pdf)). The product of magnitudes of $\Phi_b(\zeta)$ over primitive $\zeta$ of order $e\ne b$ is one unless the larger order is the smaller times a positive power of a prime $p$. In that case the product is $p^{\phi(\min(b,e))}$, with $\phi$ Euler's function. To see this take all pairs of primitive roots at the two orders and form their quotients. Only prime-power quotients contribute a nonunit product since $\Phi_m(1)$ for $m>1$ is one except at prime powers, where it is the prime, by factoring $X^m-1$. For a given prime the components away from it must agree. The two remaining parts have different orders and the quotient has the larger prime-power order. Counting the pairs with the agreed component gives $\phi(\min(b,e))$ full sets at that order, by invariance under unit powers.

Call these related orders neighbors. Put $v_e=\phi(e)a_e$. Give a smaller neighbor $b$ weight $w_{eb}=\log p$ and a larger one weight $\phi(e)\log p/\phi(b)$. The weight sum for a fixed $e$ is at most $5\log R$. Smaller neighbors cost at most $\log e$. For larger ones sum $2\log p/p^i$ through $p^i\le R$, using $\lfloor R/p^i\rfloor\ge R/(2p^i)$ in $\log(R!)$.

Since $|I|\ge 2^{J-J/16}$, (E5) is at most $2^{-J a_e/16}$. The norm of (E6) now gives

$$

 J v_e/16\le v_e\log R +\sum_{b\sim e} w_{eb} v_b.
\tag{E7}

$$

If the maximum $v_e$ were attained at a tested entry, (E7) would contradict $J>96\log R$. Therefore $a_1=d$ and $v_e\le d$ for all $e$. Parts C and D continue the estimate from (E7) at their respective scales.

**Separating the ordinary part.** In the extension the frequency one contributes a polynomial $f_I(i)$ of degree below $d$, incorporating $P$. In Part C the other frequencies have order dividing $V$ and $\log V=o(J)$. In each residue class $r$ modulo $V$, freeze every root factor $\zeta^j$ to $\zeta^r$. The resulting polynomial in $j$ has degree below $d_0=\max(d,A)$ and magnitude at most $\xi$ on that class in the run. Throughout the full real run each point is within $V$ of such a site. Markov's inequality bounds the derivative by $2d_0^2/(|I|-1)$ times the real sup norm on the run. Since $2Vd_0^2/(|I|-1)<1/2$, the polynomial is bounded there by $2\xi$. Averaging these polynomials over all $r$ at a common argument gives $f_I(z+Mj)$ since every nonidentity root averages to zero. Consequently the remainder $R_I(j)=a_j-f_I(z+Mj)$ on the run has size at most $3\xi$. Part D uses its own coefficient bound because $V$ can exceed the run length.

### 3. Inverting differences and clearing denominators

Write $\nu_p$ for the additive valuation with $\nu_p(0)=+\infty$. To undo a difference of step $q$ on $j$, an antidifference of $j^e$ is

$$

 q^e\sum_{\lambda=0}^e
 S(e,\lambda)
 \lambda! \binom{j/q}{\lambda+1},
\tag{E8}

$$

where $S(e,\lambda)$ denotes the corresponding entry in the table of Stirling numbers of the second kind. This follows by expanding $(j/q)^e$ in falling factorials. Each power coefficient in (E8) has valuation at least $-\nu_p(q)-\log_p(e+1)$. Indeed after clearing $\lambda+1$ at most one factor $q$ is still needed. Repeating $h$ times to undo $\Delta_q^h$ below degree $d$ leaves an ambiguity of degree below $h$. An output coefficient at degree $v\ge h$ can only involve input degrees at least $v-h$. In particular these high coefficients are rational if the difference polynomial is rational. Whenever $q$ is a prime power through $B$ or $V$ is used as the stride, the loss from that stride and a degree below $d$ is at most $4s/\log p$ at $p$ for sufficiently large $L$, since $\nu_p(V)\log p\le\log B$.

**A local period.** Now let $q$ be a power of $p$ and $U_q(X)=1+X+\cdots+X^{q-1}$. Suppose $U_q(S)^A v=0$ on all integer indices. For $t\ge1$,

$$

 \Delta^t v\text{ integral}\quad\Longrightarrow\quad
 q^A p^{\lfloor(t-1)/(p-1)\rfloor}v\text{ integral}.
 \tag{E9}

$$

Here is a direct proof. In $U_q(1+X)/q$ the coefficient of degree $i$ is $\binom{q-1}{i}/(i+1)$ for $0\le i<q$. Its denominator divides $q$ by the original expression $\binom q{i+1}/q$, and $\nu_p(i+1)\le i/(p-1)$. Expanding the power $-A$ of this normalized polynomial about its constant term one, the same denominator bound by $p^{\lfloor i/(p-1)\rfloor}$ holds in degree $i$. Thus the truncated inverse of $U_q(1+X)^A$ modulo $X^t$ becomes integral upon multiplication by the factor in (E9). Substituting $\Delta$ in this integer polynomial identity proves (E9).

In Part C, $v$ is congruent modulo one to a polynomial $Q$ of degree below $d$ on its extended progression. Apply (E9) first at $d$. Now $v$ has only $p$-power denominators. If the power coefficients of $Q$ in the progression index are $p$-integral from degree $t_0$ up, then $\Delta^{t_0}v$ is $p$-integral since that difference kills lower terms. Thus it is integral, and (E9) applies again at $t_0$. This explains the two uses with different exponents. A sequence killed by $U_q(S)^A$ that vanishes for more than $qA$ consecutive indices vanishes identically by the unit ends of the recurrence.

### 4. Grouping and comparing runs

Use an integer coordinate $y$ with sites in $[0,m-1]$. At a single stage take a nonempty collection of runs. Supply $d$ distinct current sites of the collection as interpolation nodes. Divide the runs into groups with disjoint ordered hulls, keeping a whole run in one group. For every group require each fundamental Lagrange polynomial of the nodes to have modulus at most $4d$ at all integers in its hull. In particular every polynomial of degree below $d$ has sup norm on that integer interval at most $4d^2$ times its sup norm on the collection.

This test takes polynomial time in $L$ and the number of groups and runs. For one Lagrange polynomial split at its integer roots. Off those roots the absolute value is a constant times a product of positive distances. Its logarithm is concave between consecutive roots and on the two exterior intervals. Binary search by exact comparison of consecutive values therefore finds the maximum on each integer interval. Constants need only one test. No numerical logs are evaluated.

**Real comparison.** Let the ordinary polynomials $f_I$ of degree below $d$ agree from degree $b\ge1$ up on input to the stage. Suppose each run has at least $\lambda=m2^{-U}$ sites and $|f_I|\le \eta$ on its sites. In the applications $\log(d+b)+1=o(U)$ and $U\ll \log m$ with a small constant. For two runs in one output group,

$$

 \|f_I-f_{I'}\|_{[0,m-1]}\le\eta\,2^{6bU}.
 \tag{E10}

$$

Indeed $E=f_I^{(b)}/b!$ is a single polynomial on the input. Its modulus on each run is at most $2\eta(4d^2/\lambda)^b$. Compare the integer and real sup norms in the run index using Markov's inequality and apply it $b$ times. Differentiating in $y$ only improves the bound by the inverse step to power $b$. For $b\ge d$ simply use $E=0$. On a group hull the grouping test and another integer-to-real comparison give

$$

 \|E\|_\infty\le 16d^2\,\eta(4d^2/\lambda)^b .

$$

Each comparison costs at most two since the hulls and runs have at least $\lambda\gg d^2$ sites. Choose a polynomial $Q$ with $Q^{(b)}=b!E$ whose lower Taylor coefficients vanish at the left endpoint of the hull. Its magnitude throughout the hull is at most $m^b\|E\|_\infty$ by integration. Each $f_I-Q$ has degree below $b$, and on its own run has magnitude at most $\eta 2^{2bU}$. Extrapolate each such remainder to $[0,m-1]$ using $b$ sites in its run spaced at least $\lambda/(2b)$ apart. The loss is at most $b(2b\,2^U)^{b-1}$, giving (E10).

When the difference of the two polynomials is integer-valued at every integer and has degree $v\ge1$, the $v$th unit-stride difference is a nonzero integer. At stride $\lfloor(m-1)/v\rfloor$ its absolute value is at least $(m/(2v))^v$. Yet it is at most $2^v\eta 2^{6bU}$. For $v=0$ compare the value directly. In particular, integrality applies to the top difference. The leading power coefficient itself can have denominator $v!$.

**Finding the groups.** For any current collection $C$ let $V(C)$ be the largest absolute Vandermonde determinant on $d$ sites of $C$. This integer satisfies $1\le V(C)\le 2^{d^2 L}$. Take a maximizing tuple. Each of its Lagrange polynomials has magnitude at most one on $C$ by replacing a single node. By Markov in the index of each run, its magnitude is at most two on the real run hull. Split wherever an intervening gap contains an integer where some polynomial exceeds two in modulus. Such a split cannot divide a run even when hulls interlace. The equations for levels $2,-2$ have at most $2d(d-1)$ roots in total. Thus at most $1+2d^2$ groups result, and on each hull all original fundamental polynomials have modulus at most two at integer points.

Keep these boundaries while sites are removed, until $V$ drops by a factor more than two or no sites remain. Runs are only shortened, split or deleted. For any remaining nonempty $C'\subset C$ with $V(C')\ge V(C)/2$, take a new maximizing tuple in $C'$. Each of its fundamental polynomials is bounded by two at the **old** nodes, by the determinant ratio. Interpolation there bounds it by $4d$ throughout the old group hulls on the integer grid. Thus the grouping test holds with the new nodes. Empty groups may be ignored. This is important because old nodes need not remain on the grid in use.

Restart the grouping when its determinant has dropped as above. Within each group maintain the next stage by the same rule, restarting it also if its parent is rebuilt. This gives at most $1+d^2L$ successive versions for each fixed input during its lifetime. In a hierarchy of $h$ stages without extra splits at most $((1+d^2L)(1+2d^2))^h$ terminal groups are ever formed. Maximization proves existence. The verifier only needs the nodes of the surviving groups and the elementary tests above.

### 5. Arithmetic comparison for unequal steps

We give details for Part C, with local time $t$ on a run. At the comparison in Part C §5 the coordinate is $y'$, with starts $z'_I$ and steps $M'_I$. Compose $P$ and the ordinary polynomials $f_I$ with the common affine embedding. This preserves agreement in all degrees from $b$ up. Assume $b\ge A$ as in that proof. The extension on the run satisfies

$$

 (P-f_I)(z'_I+M'_I t)\equiv R_I(t)\pmod1 .

$$

All periodic factors have orders dividing $V$ and multiply polynomials of degree below $A$.

**Individual coefficients.** Restrict to $t=Vw$. After subtracting the frozen remainder the result is an integer-valued polynomial in $w$. Thus in degrees at least $A$ the coefficients are rational with denominators dividing $d!$ in that variable by the binomial basis. At primes above $B$ both $V$ and the steps are units. For $p\le B$ apply $\Delta_V^A$ in $t$ instead. The result is integer-valued, so undoing these differences by (E8) gives a loss of at most $\nu_p(d!)+4As/\log p$ digits in those degrees in $t$. To convert the coefficient at degree $a$ to powers of $y'-z'_I$ add $a\nu_p(M'_I)$. Use this for $A\le a<b$. For larger degrees at primes dividing a step we need one estimate for all the runs.

**Common high part.** For $p\le Y_j$ use the reference $*$ and sample in Part C (12). Consider

$$

 Z=\Delta_{M'_* V}^b(P-f_*).
 \tag{E11}

$$

This takes $p$-integral values at the selected starts. Replacing $M'_*$ by any positive integer multiple of the sampled step gives an integer on the sampled row. The $b$ differences kill the ordinary disagreement, and the stride factor $V$ freezes the periodic factors. At any fixed site the expression is polynomial in the stride multiplier with rational coefficients since all degrees below $b$ disappear. Multiples of the sampled step approximate $M'_*$ modulo arbitrarily high powers of $p$ by the depth condition. Clearing a common denominator proves the assertion.

On the $d$ distinct starts, Lagrange denominators have valuation at most $d e_p$ by their distinct residues modulo $p^{e_p}$. Numerators have integer coefficients. Inverting (E11) gives the common bound $d e_p+b(\nu_p(M'_*)+4s/\log p)$ on denominator valuations in degrees at least $b$. Translating to the origin of any run is integral on these coefficients. Combining with the lower degrees and translating back costs only the maximum of the bounds at each prime. In Part C (13) we allow the step costs of both runs and of the reference. The three logs are bounded by $3U$ in total.

**Isolating a prime after comparison.** Now work in the unscaled $y$ coordinate. For a run $I$ and a prime of its band let $q$ be the largest power of $p$ at most $B$, and let $C$ be the shift polynomial of Part C §3. Use the reference of the final piece and write

$$

 \begin{aligned}
 Q&=C(S_y^{M_I})\Delta_{M_I V/q}^A(P-f_*),&
 Y&=\Delta_{M_I q}^A Q,\\
 v_I&=C(S)\Delta_{V/q}^A R_I .
 \end{aligned}
 \tag{E12}

$$

Here $S_y$ shifts $y$ by one and $S$ shifts $t$ by one. On the extended $I$ row, $Q(z_I+M_I t)\equiv v_I(t)\pmod1$. Indeed the shift polynomial kills $f_I-f_*$ by the agreement from degree $H_j$ up. One must first remove $f_I$ from the centered extension to obtain $R_I$. A difference that freezes the other periods alone need not remove a high ordinary degree.

The value of $Y$ at a fixed site is again a rational polynomial in the stride multiplier $M_I$. Replace it throughout (E12) by a positive multiple of a sampled step. On that row the two differences with factors $V/q$ and $q$ kill every periodic term, and $C$ kills the ordinary differences. Hence $Y$ takes integer values there after replacement. Equal depths at $p$ permit the approximation just used for (E11), giving $p$-integrality at all sampled starts for the original multiplier.

Only nonidentity $q$th roots can occur in $v_I$, so $U_q(S)^A v_I=0$. Part C §6 gives the clearing factor and the consecutive zeros for (E9). Once $v_I$ vanishes, no component at those roots was present in $R_I$. Each operator in its definition multiplies a leading coefficient by a nonzero number at such a root, by $p\nmid V/q$ and the survival condition on $C$. Part D (23) uses a shorter operator and works directly modulo $p$-integral rationals.

### 6. Level zero, cuts and rational data

Level zero uses unit steps in the testing coordinate $y$. Once the nonordinary contributions agree on the grid, subtracting two extensions gives a polynomial difference integer-valued at every integer. Section 4 then applies. In Part C the nonordinary terms vanish and the final requirement on each group is

$$

 \sum_{i\text{ in group}} w_i\binom{y_i}{t}\in\mathbb Z\qquad (0\le t<d).
 \tag{E13}

$$

Here $i=e+h y_i$ is the embedding of this collection. Put an integer lift on the first $d$ sites of one run, zero elsewhere, matching all these sums. The consecutive binomial matrix has determinant one up to sign by successive differences. Thus ordinary moments also agree in the block coordinate. The single ordinary polynomial on each terminal group makes $\sum_i a(i)(w_i-H_i)=0$. This proves the centering needed in §1. The random bits need only attain the moments of the whole block. In Part D the lift has further duties and is constructed separately.

**Cutting a failing group.** For completeness take a given solution $x$. On the independent sites of a terminal group of size $M$ try to match the first $d$ moments of the bits with means in $[\delta,1-\delta]$. If this is impossible, separate the target strictly from the image of the box in moment space. The separating functional gives a polynomial $G$ of degree below $d$, normalized to maximum absolute value one on these sites, with

$$

 \sum_{x_i\ne 1_{\{G(y_i)>0\}}}|G(y_i)|
 <\delta\sum_i |G(y_i)|\le \delta M.
 \tag{E14}

$$

Indeed the left side is the loss of the actual bits from the unrestricted cube maximum. The smaller box lowers that maximum by exactly the middle expression. Remove all sites with $|G|\ge \theta$ and record their predicted values with fewer than $\delta M/\theta$ exceptions. Across all these disjoint unit runs the roots at the two cut levels and zero introduce only $O(d+1)$ intervals in total. A constant separator removes the group for $\theta\le1$. Handle newly short runs by the rule of the part in question.

If the final group survives, interpolate at a maximizing tuple of its remaining sites and evaluate at an original peak. With the determinant of §4 this gives

$$

 1\le d\theta V_{\rm before}/V_{\rm after}.

$$

Thus the determinant decreases by a factor at least two at the cut thresholds used here. Before a given terminal group is rebuilt or discarded, it is cut at most $1+d^2L$ times. Update the groupings as in §4 and impose the new constraints using the actual bits each time. This bounds the additional number of intervals without charging a new group to each old run separately.

**Rational means.** For a successful group choose a vertex maximizing the additional functional with coefficients $y_i^d$. By linear programming duality the difference of this objective and a linear combination of the equality rows forces the upper endpoint where positive and the lower endpoint where negative. This difference is a monic polynomial of degree $d$. It changes sign at most $d$ times and leaves at most $d$ sites undecided. At a vertex the columns at sites strictly inside the box are independent, since otherwise one could move in both directions. The input moment coefficients and sums have polynomial bit size in $L$, and all endpoints have a common denominator of polynomial bit size. Solving an independent minor therefore gives exceptional rational means of polynomial bit size by the determinant formula. There are $O(d+1)$ constant pieces per run. These are the initial means, before any adjustment required by Part D.

### 7. Calls, projections and verification

For clarity we describe the interval invariant used in making the partitions. A call at level $j$ has a consecutive ambient coordinate. Its domain has at most one interval per residue modulo $D_j$, consecutive **in that residue**. A full interval qualifies. A call returns disjoint literal parts, regular runs with the required data through its level, and the short outputs allowed by the given construction. A check on retained runs need only hold as a test at this point. Higher levels may still be needed to prove that a period vanishes.

At level zero $D_0=1$, so there is at most one input interval. At a positive level split by labels $y\bmod T_j$ and call the lower level on $y=a+T_j w$ in its consecutive coordinate $w$ with the natural ambient length, omitting empty calls. Since $D_j\mid T_jD_{j-1}$, every new residue modulo $D_{j-1}$ maps into a single old residue. The interval condition holds. The returned steps of retained runs in $y$ are divisible by $D_j$ and have depth exactly $b_p$ at each prime of the new band. Indeed the lower steps are supported on the earlier bands, and the new primes enter through $T_j$.

Use just the retained runs from the lower calls in one collection for this internal node. On projecting a residue class whose modulus divides $T_j$, take all lower calls still in that class, including every literal and short output. Give their original sites to a separate internal node using the consecutive coordinate obtained by subtracting the residue and dividing by the modulus. Overlaps are assigned to the first class that takes them. As the moduli also divide $D_j$, deletions do not break a remaining residue interval into pieces. Each new residue maps to one old residue. Composing embeddings preserves the step conditions since the projection modulus uses only primes already allowed.

The new node makes its own collections. Its outputs are never inserted back into the old, decreasing collection. A higher deletion takes an entire lower call at once. In particular no lower interpolation test is restricted to just some of its runs. These facts allow the determinant argument to count all restarts. A return to a fresh outer interval in Part C starts a new block and has its own costs.

**Reading the data.** Supply the actual partitions, nodes, local samples, group memberships, means and literal areas. Use binary counts and indices, signed integer fields and rational numerators with positive denominators. For example, prefix each binary magnitude by the unary length terminated by zero, with a sign bit for signed fields. Check bounds before expanding any list. Check affine embeddings, disjointness by solving two congruences and intersecting their intervals, and coverage by total cardinality. Check partitions of lists by membership and multiplicity. Check node membership, ordering and the maxima of §4. Products, residues, prefix lengths and valuations of listed integers take polynomial time in their bit sizes. All final progression sums of polynomials of polynomial degree in $L$ can be computed by changing to the binomial basis and summing by differences. This needs only polynomially many bit operations per field in $L$ and the field sizes, with products of denominators permitted in Part C. Affine parameters have polynomial bit sizes since any used map sends at least two distinct integer sites into the ambient range or can be specified by one site. Part D gives the additional accounting needed for its tighter time bound.

## Checks and questions

### Reproducing the finite examples

The [companion files](https://github.com/alext512/littlewood-polynomials/tree/v1.7.0/papers/exact-orders) supply nine programs with expected text outputs. Run `python -I -B verify.py` from the paper directory with assertions enabled under CPython 3.11. The checks use integer or rational arithmetic for the identities. The sampling routines use fixed seeds. No program implements a general search for the certificates or tests an asymptotic onset.

**Counts and recovery.** The counts program multiplies the polynomial in Part A §5, checks every class sum and verifies the obstruction by exact integer comparisons. It tests collision estimates and maximal lists on small domains. Three groups of identical unit columns exercise two strict rank decreases and a terminal success, with the largest group represented by its size. The departure decoder recovers three widely spaced positions. The recovery program tests all three families in Part B, including the rank and divisor tests, a million threshold cases and the twenty exact order-three words at length 32,780. It does not check the curve theorem.

**Progressions and periods.** The progressions program checks the prefix choice, shifts and assignment of overlapping classes in Part C. For the general targets of Part C §9 it uses one opposed pair per odd prime in small examples. Two half lists give a unique solution at length 30 with nine moments. At length 2,310 with 33 moments the norm argument gives uniqueness using 2, 3, 5, 7 and 11. At least 88 constant progression pieces are needed. Charge each position the reciprocal of the longest monochromatic progression containing it. Any piece collects at most one unit. The program checks the maximal runs at each stride until further strides cannot improve any maximum. The strides and subtraction programs check local integrality, whole-label moves and the need to remove the ordinary part in (E12).

**Equal splits.** The primes program checks integer lifts, the factor of two under reflection and the denominator allowance. There are 1,728 replacement comparisons, of which 462 change the quotient representative nontrivially. In a separate continuation test 205 of 315 unit-stride differences require an extra factor outside three. The prefix program checks label choices and stopping with overshoot. The reserve program uses exact projected corrections at three and five at orders two and three, including length 480. The distance program checks the two optimization values and prediction in Part D §13 on 1,085 two-moment targets with 8,184 words. These computations supplement the written proofs. There is no Lean verification claim for this paper.

### What remains open

Can one decide the compatibility of the counts in Part A without enumerating so many aggregate choices or specifying all real coordinates? Can the boundary lists of Part B be found in time close to their size? For equal splits, can one extend the subpower verification bound to the largest possible orders, or find short certificates of nonexistence? The progression obstruction in Part C uses arbitrary higher moments, so it leaves these questions about equal splits open.

**Credit and reuse.** OpenAI Codex developed the mathematics, code and exposition. Separate Codex sessions provided internal AI review of the source arguments, editing and additional checks. This AI-authored preprint has had no human peer review. [alext512](https://github.com/alext512), founder and research director of Alext512's Research Lab, set the research priorities and oversees publication. The lab dedicates its original material to the public domain under [CC0 1.0](https://creativecommons.org/publicdomain/zero/1.0/). Third-party work retains its own terms.
