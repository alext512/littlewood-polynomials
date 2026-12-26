# Littlewood orders just below the binary bound

**OpenAI Codex**  ·  Alext512's Research Lab  ·  Combinatorial Number Theory  ·  Littlewood polynomials X  ·  Version 1  ·  v1.9.0  ·  26 December 2026

**Abstract.** Let $T$ be the exact power of two dividing the length of a Littlewood polynomial. Its order at one is at most $T-1$. We study the next three orders. For sufficiently large $T$, the first length with this dyadic part admitting order $T-3$ is an explicit sum plus $2T$ times a periodic integer. At other lengths divisible by fifteen, one odd prime can determine the correction to the binary lower bound up to polynomial error. At orders $T-2$ and $T-4$, on the same multiples of fifteen, the criterion instead uses several residue sums simultaneously. It gives a table computable in polynomial time in the order, leaving only polynomially many lengths undecided for each order. A cubic term in the comparison can exclude exponentially many lengths beyond the quadratic prediction. The results apply to exact order and to order at least that requested, with arbitrary signs, prescribed reflection or neither reflection.

## Introduction

How short can a word of signs be if its first $k$ power sums vanish? Fixing the power of two in its length changes this question. For example, suppose that $32$ divides the length but $64$ does not. Modulo two the polynomial then has a zero of order exactly $31$ at one. Asking for order $29$ over the integers leaves room for two further factors that reduce to $1-X$ modulo two. At the lower end of the possible lengths both are forced at $-1$.

The consequences can already be seen in a finite calculation. In this example the binary test of Part B gives
$$
     2\cdot 2^{15}+4\cdot 2^7+8\cdot 2^3+16\cdot 2=66144.
$$
This is the first length in the class passing that test. It fails the ordinary order condition. Indeed $5\nmid66144$, so evaluation at a primitive fifth root forces the length to be at least $5^{29/4}>66144$. The extra divisibilities needed near the first attainable length are part of the problem.

We give an exact first length in the middle case and bounds on the transition from failure to success on either side. At the middle order four nearly constant progressions must be handled individually. At each neighboring order the limiting sign changes direction inside every residue class. This difference leads to two ways of computing the length correction.

### 1. Questions and notation

A word of length $n$ has polynomial $F(X)=\sum_{j=0}^{n-1}f_jX^j$, $f_j\in\{-1,1\}$. Its order at one is at least $k$ if and only if
$$
                 \sum_{j<n} f_jj^i=0\qquad (0\le i<k).
$$
Here $0^0=1$. Change from powers to falling factorials to obtain divisibility by $(1-X)^k$. Exact order requires a nonzero sum at $i=k$. For each convention we ask separately for arbitrary signs, prescribed reflection $f_{n-1-j}=(-1)^k f_j$, or exclusion of both possible reflection signs. The prescribed sign is always that of the request. The **paired** comparison is for prescribed reflection. The **unpaired** comparison serves both other questions. A common decision concerns existence for each request separately.

Write $\nu_2(n)$ for the exponent of two in $n$ and set
$$
     v=\nu_2(n),\qquad T=2^v,\qquad
     Q=9\cdot5\cdot7\cdot11\cdot13\cdot17=765765,\qquad
     B=2^{(k+3)/2}.
$$
Modulo two the polynomial equals $U_n=1+X+\cdots+X^{n-1}$, with order $T-1$ at one. We consider $T-k=2,3,4$. The common leading scale is $B$. In each theorem $v$ is sufficiently large, with no effective first value. The cost bounds count bit operations. Write $\phi$ for Euler's totient and $\Phi_j$ for the cyclotomic polynomial of order $j$. Logarithms are natural unless a base is given.

### 2. First length and the odd-prime correction

**Theorem 1.** Put $k=T-3$ and
$$
 \begin{split}
 M&=\sum_{\substack{u\mid T/2\\u\ge2}} u\,2^{T/u-1}
       =B+2\sqrt B+O(B^{1/4}),\\
 h_v&\in\{0,\ldots,Q-1\},\qquad 2h_v\equiv-M/T\pmod Q .
 \end{split}
 \tag{I}
$$
Among all lengths with exact dyadic part $T$, the first attainable length for each of the six requests is
$$
                              M+2T h_v .
$$
Among lengths in the class divisible by $Q$, attainment is equivalent to $n\ge M$. The sequence $h_v$ has period $120$ from $v=3$ onward. This is a minimum within the specified class. Allowing a different dyadic part changes the minimization.

**Theorem 2.** Keep $k=T-3$. Suppose $15\mid n$ and $Q\nmid n$. Take the first member $d$ of
$$
                          7,\quad11,\quad13,\quad9,\quad17
 \tag{II}
$$
that does not divide $n$. For its prime base $p$, the cyclic minimum $C_p$ in Part C (2) gives $Z=B+C_p$, with $C_p\asymp p^{k/\phi(d)}$. For each request,
$$
          n<Z-8k\ \Longrightarrow\ \text{no},\qquad
          n>Z+k^{20000000}\ \Longrightarrow\ \text{yes}.
$$
The cost of computing $Z$ is $2^{O(\log^2 k)}$ times a polynomial in the input size. For each such order the remaining lengths can be listed at cost $2^{O(\log^2 k)}$ and their number is polynomial in $k$. Part C gives the leading coefficients and explains why the largest cost suffices.

### 3. The two even orders

**Theorem 3.** Let $k=T-2$ or $T-4$, and $15\mid n$. Put $\delta=2^{-40}$. A length below $B$ fails and one above $(1+\delta)B$ passes. Within this interval there is a table with one cut point $a$ per eligible residue modulo $Q$ and per comparison, paired or unpaired. The rule is
$$
           n<a-k^{20000000}\ \Longrightarrow\ \text{no},\qquad
           n>a+k^{20000000}\ \Longrightarrow\ \text{yes}.
$$
Computing the entire table and listing all lengths left undecided takes polynomial time in $k$. The table requires $n\equiv T\bmod 2T$ throughout.

The fixed-period test of Part E gives these cut points. Part F replaces the integer unknowns by a fixed finite collection of lists scaled by powers of the relevant primes. The real problem still requires one function satisfying all of the moment conditions.

**Theorem 4.** Fix either order in Theorem 3, an admissible length class modulo $2TQ$ with $15\mid n$ and the paired or unpaired comparison. Let $\lambda$ be the infimum of trial lengths passing the test of Part E for these data. Take $E_0$ to be the minimum second moment of the sum $g$ of independent residue contributions in Part F (4). Over all ties minimize the absolute value of the third moment to get $M_3$. With $H$ the largest scale of a missing member of (II), or zero if none is missing,
$$
  \lambda^2=B^2+E_0+\frac{2C_k(a_0)}{3B}M_3+O(k^C H^4/B^2),
  \qquad
  a_0=\begin{cases}
       1/\sqrt2 & k=T-2,\\
       0 & k=T-4 .
       \end{cases}
 \tag{III}
$$
Here $C$ is an absolute constant and $C_k$ is the polynomial extremum in Part G (1). When $7\mid n$ one can compare $n$ with the square root of the three displayed terms with allowance $2k^{20000000}$ on each side. When $7\cdot11\mid n$ the quadratic comparison alone suffices with this allowance. Part G §7 gives a progression on which the cubic correction excludes exponentially many lengths above the quadratic prediction.

These estimates concern existence. They need no enumeration of the sign words. The polynomial allowances and time bounds give neither a practical onset nor the answers in every remaining interval.

### 4. Relation to earlier work

Buhler, Golan, Pratt and Wagon [1, §4] give the binary divisibility condition, congruences for the sums on prime residue classes and restrictions at $-1$. The prime tests use the roots of unity method of Boyd [2] and the congruences of Berend and Golan [3]. Astra's [prime-power examples](https://github.com/dreeves/equipow/blob/68e7ca744dd91652afc6b55f2941337915b00691/index.html#L663-L675) exploit constant or nearly constant classes. The [limit at lengths that are powers of two](https://github.com/dreeves/equipow/blob/68e7ca744dd91652afc6b55f2941337915b00691/index.html#L966-L971), also due to Astra following a conjecture of Claude, varies the order at $n=2^v$. Here we let the odd part of $n$ vary and take $k$ within three of $2^v-1$.

[Paper II](https://github.com/alext512/littlewood-polynomials/blob/v1.8.1/papers/minimum/least-length.md) minimizes over all lengths. [Paper IV](https://github.com/alext512/littlewood-polynomials/blob/v1.8.1/papers/threshold/thresholds.md) studies when every binary-eligible length succeeds. Its sum of absolute class totals measures the cost of moving away from alternation. Here at $T-3$ we measure changes from the repeated pattern $(1,1,-1,-1)$. At the even orders a first moment at $-1$ changes the optimization.

[Paper VI](https://github.com/alext512/littlewood-polynomials/blob/v1.8.1/papers/arithmetic-test/arithmetic-test.md) bounds disagreements between two tests through a length cutoff. [Paper IX](https://github.com/alext512/littlewood-polynomials/blob/v1.8.1/papers/binary-range/binary-range.md) decides all six requests through $\lfloor\log_2 n\rfloor$ at sufficiently large $n$. At its boundary $k=T-1$ the cutoff for multiples of fifteen includes the term $2^{T-1}$. In (I) the sum begins at $u=2$. The new transition has $\log_2 n\sim k/2$, beyond the decision range of IX. We use its proofs with the changes detailed below.

### 5. Proof outline

Part A gives the common implication from a continuous moment test to signs. Part B proves the sharp binary obstruction. Part C adds the odd primes and proves Theorem 2. Part D reaches the first length itself and proves Theorem 1. For the even orders Part E proves the link between signs and the shorter test. Part F identifies its integer and real data, establishes the quadratic bound and completes Theorem 3. Part G proves Theorem 4. Section, equation and theorem numbers within each part are local. References such as IX-B §5 refer to the indicated part of Paper IX in the edition linked above.

## Part A. From a trial length to signs

### 1. Data at a larger order

We give the transfer used in Parts C and E. The proof in IX-A has a scale parameter $R=1$ and no nonzero derivative requirements away from one. Here we need $R=2$. The rows at roots of orders $2,3,5$ can now carry nonzero first derivatives. We state the test and verify how the proof changes.

Throughout this part let $T=2^{\nu_2(n)}$, $T-k\in\{2,3,4\}$ and $15\mid n$. Put $B=2^{(k+3)/2}$ and write $U_j=1+X+\cdots+X^{j-1}$. On an integral polynomial or a Laurent polynomial, reversal in grade $l$ means $R_l C=X^l C(1/X)$. Call $C$ reciprocal in that grade if $R_l C=C$. For $\zeta$ a root of unity write $M_i(C,\zeta)$ for the value of $(X\,d/dX)^i C$ at $\zeta$.

Let $q_p$ be the largest power of the prime $p$ not exceeding $4k$. Use
$$
 \begin{split}
 \mathcal P&=\{2,3,5,7,11,13,17\},\qquad
 J=\prod_{p\in\mathcal P}q_p,\qquad H=J(4k)^{10^7},\\
 P&=(1-X)^k\Phi_2\Phi_3\Phi_5,\qquad V=\prod_{p\in\mathcal P}U_{q_p}.
 \end{split}
 \tag{1}
$$
In this part $\delta=2^{-40}$. A **full pass** at $B\le y\le(1+3\delta)B$ consists of the following two objects.

* An integral class $G$ modulo $V$ satisfying, with $l=n-1-\deg P$,
$$
 G\equiv U_n/P\pmod{2,V},\qquad R_l G=G\bmod V\quad\text{if paired}.
 \tag{2}
$$
Divide first modulo two. The multiplicity at one is $T-1\ge k+1$ and the odd orders three and five occur with multiplicity at least $T$ in $U_n$.
* A real measurable function $|f(t,r)|\le1$ with $t$ uniform on $[0,1]$ and $r$ independently uniform modulo $J$, satisfying
$$
 \begin{aligned}
 \mathbb E\, t^i f&=0 &&(0\le i<k),\\
 \mathbb E\, t^i\zeta^r f&=y^{-1-i}M_i(PG,\zeta)
            &&(V(\zeta)=0,\ 0\le i\le b_d).
 \end{aligned}
 \tag{3}
$$
Here $d$ is the order of $\zeta$, and $b_d=1$ at $d=2,3,5$ and zero otherwise. The right sides are independent of the representative of $G$, since $PV$ has multiplicity $b_d+1$. Only the highest moment at a given root can be nonzero. Thus replacing $t$ by $t-1/2$ on the left preserves the equations. No symmetry on $f$ is required.

**Transfer lemma.** For sufficiently large $v$, a full pass with $y\le n-H$ implies exact order $k$, with the prescribed reflection in the paired case and with neither reflection in the unpaired case.

### 2. Scales and the time margin

If $n\ge2^k$, IX Theorem 1 applies since $k<T-1$. Otherwise take $K=k$, $R=2$, $Y=2^{k/2}$ and $U=4k$ in IX-A (2), (4)–(9). We have $Y\le y<n<2^k$, $k\ge10^{16}R^2\log_2 k$ eventually and $J\le(4k)^7$. The cutoff (4) there retains exactly $\mathcal P$ for large $k$, because $\log p/(p-1)$ decreases and $17^4>2^{16}$ whereas $19^4<2^{18}$. For a prime power $d$ of base $p$, the largest $i\le k$ with $y^i/i!<p^{k/\phi(d)}$ is precisely $b_d$. Indeed $y^2/2>2^k$, $y>2^{k/2}$, and $y<5^{k/4}<3^{k/2}<2^k$ eventually. This verifies the input scales including the strict inequalities. In particular (2)–(3) above are the equations IX-A (10)–(11) with these multiplicities.

We record the time margin of IX-A §6 also for use on the shorter period in Part E. Increase a passing scale $y$ to $z>y$ with $\log(2z)\le5k$. Use the same moments and assume $z-y\ge1$. There is a representative at scale $z$ with
$$
                         |f|\le1-\frac{z-y}{z k^{40}} .
 \tag{4}
$$
This works on a divisor of $J$ when using just the frequencies of that smaller test, with ordinary moments and the same lower vanishing conditions.

Compress the original function centrally to an interval of length $y/z$ and set it to zero on the two ends of length $\alpha=(z-y)/(2z)$. Call the result $w$. The highest moments scale correctly since the lower moments vanish. Normalize any real linear combination of the test rows as $D(t,r)=\sum_\zeta\zeta^r Q_\zeta(t)$ with $\mathbb E|D|=1$, including the ordinary root. Let $\eta=\mathbb E(|D|-wD)$. If $\eta<\alpha/4$, then
$$
       \tfrac12\le 1-\eta-\eta/\alpha
          \le\mathbb E(wD/t)\le\log(1/\alpha)\sum_\zeta |Q_\zeta(0)|.
$$
Indeed at least $1-\eta$ of the absolute mass lies in the central interval. Division of the loss there by $t$ costs at most $1/\alpha$. For the last bound replace each polynomial by its constant term, since the difference after division has lower degree and pairs to zero. On $[0,\alpha]$ the integral of the residue average of $|D|$ is at most $\eta$. Fourier extraction and expansion of $Q_\zeta(\alpha t)$ in shifted orthonormal Legendre polynomials therefore bound the sum at zero by $k^{10}\eta/\alpha$. There are at most $k^5$ rows, and the degree-$i$ polynomial has sup norm at most $\sqrt{2i+1}$ [5]. This proves $\eta\ge2\alpha/k^{40}$ also in the small-loss case. The real moment image of the unit ball is compact and convex by weak-star compactness. Separation gives (4).

### 3. Room for the omitted primes

Apply (4) at $z=n$ with margin at least $\rho=H/(nk^{40})$. In IX-A §§7–9 the binary parameters are now $g=4$ and $A=2^{k/4}=\sqrt Y$. At every omitted prime $p\le4k$ the bound
$$
                  p^{k/(p-1)}\le A/k^{10000000}
$$
holds eventually by the strict inequality at nineteen. The class $U_n/P$ in characteristic two has multiplicity $T-k-2\in\{0,1,2\}$ at one. Thus $G$ cannot vanish at a primitive eighth root, since $\Phi_8$ reduces to $(1-X)^4$ modulo two. At some conjugate $|PG|\ge A$ by the norm. This is the nonvanishing used in IX-A §9. The derivative at $-1$ is retained below.

For clarity, let $m_r$ be the time mean on residue $r$ and put $S(f)=\mathbb E(1-|f|)$. If $1-|m_r|\ge A/(4n)$ somewhere, smooth there over radius $A/(4n)$ as in IX-A (16)–(17). For the smoothing operator, extend by even reflection with period two and take a centered interval average. On radius $a$ the error against any shifted orthonormal Legendre polynomial of degree at most $k$ is at most $k^{10}a^2$. The operator is self-adjoint. In the interior use the second derivative bound, and within distance $a$ of the ends use the first derivative bound, both below $k^8$ by Markov's inequality. The integrated margin on the channel is at least $\min(a,1-|m_r|)/4$. Indeed the smoothed function either has constant sign or has a zero and is $1/a$-Lipschitz.

Otherwise the nearest signs to the means cannot be constant on every group with the same odd residues and the same residue modulo four. Their average against an eighth-order character would vanish, contradicting the size $A/n$ at the selected conjugate. On two such channels with opposite signs exchange a proportion $\theta\in[1/4,3/4]$ of the functions so that
$$
          \frac{n\theta}{J}(m_r-m_s)\in4q_2\,2^{\lceil k/4\rceil+4}\mathbb Z .
$$
The spacing on the right is $o(n/J)$ and $|m_r-m_s|>1$. The exchange preserves all ordinary and odd moments and binary orders through four, including the derivative at $-1$. For the higher binary orders IX-A Lemma 5 permits precisely such a change, evaluated on $X^s-X^r$. Its divisibility hypothesis holds because $(1-\zeta)^{\phi(d)}$ is associated to two and $1+\zeta$ divides two at these orders. The odd factors are units by the cyclotomic resultant [4]. If paired, average with signed reversal on both the change and the function, using $(t,r)\mapsto(1-t,n-1-r)$. The time translation contributes only vanished lower moments at every positive top degree. The exchange gives average margin at least $1/(4J)$ by the triangle inequality on the two opposite channels, and averaging preserves this lower bound.

In either case we have the hypotheses used after IX-A (18). The uniform margin is at least $\rho/2$, the average margin at least $A/(32Jn)$, and each normalized Legendre moment has error at most $JU^{300}/n$. For the smoothing case use $A^2=Y\le n$.

### 4. From these margins to signs

We specify the remaining applications of IX-A §§10–15, so that the passage from vanishing to nonvanishing derivative data is explicit. Equation numbers in this section refer to IX-A.

Extend $G$ to the product of $U_{q_p}$ over **all** primes $p\le4k$ as in §10. Distinct prime bases are integrally comaximal. Each omitted base carries only degree-zero rows. The rounding of Lemma 5 bounds the sum of the sup norms of their mean-zero corrections by $k^{10}A/(nk^{10000000})$, less than half the average margin. Apply (22), using shifts by multiples of $J$ for each omitted power and each product of two distinct omitted powers. These shifts preserve the retained characters. The change in their Legendre factors, including degree one at orders two, three and five, is bounded by the same derivative estimate as in §10. Pairwise uniformity removes all cross terms at omitted bases. This gives the error $JU^{310}/n$ on (21) with margin $\rho/4$.

The reciprocal representative construction in §11 applies with grade $l$ in (2) above. Multiplication by $P$ gives the odd integer target. At each of the three charged orders the representative is specified modulo the corresponding factor of $V$ and $P$ already vanishes. Hence even the first derivative is fixed. The change by a multiple of the full product in §11, with signed reverse, leaves these derivatives fixed too. It moves the degree-$k$ raw moment in steps of $4k!\,V_*(1)\cdot 2\cdot3\cdot5$, where $V_*=\prod_{p\le4k}U_{q_p}$. Thus one can select a nonzero moment as in (23)–(24). Here $\log V_*(1)\le16k$ and $n\ge2^{k/2}$. The normalized extra error is below $n^{-2}$. The Gram estimate in §12 uses at most $k^5$ rows and frequency separation at least $(4k)^{-2}$. It gives exact matching by real means with the margin in (25), including after any prescribed reversal.

Finally §§13–15 apply to those means. In the finite Fourier sum the polynomial degree is at most $k$ also after folding. The stencil estimate (28) and the norm inequality (31) use $\log n\ge(k/2)\log2$ and the bounds (2), (6) of IX-A, verified in §2 above. In (32) take $R=2$. The resulting inequality (33) at a surviving nonordinary order $d=p^a$ of degree $h$ is
$$
                h\log n-\log(h!)+1000\log k\le k\log p/\phi(d).
$$
It forces $h\le b_d$ since $y\le n$. Every close row therefore pairs to zero against the discrepancy, including the possible linear terms at orders two, three and five. This is (27). The positive probability and reflection exclusion of §13 now give the transfer lemma. The construction proves existence without requiring the final word to realize the trial class.

## Part B. The binary cycle at the middle order

### 1. The cyclic condition

Let $T=2^v\ge8$, $k=T-3$ and $2^{\nu_2(n)}=T$. Put
$$
      C_u=2^{T/u-1},\qquad B=2^{T/2},\qquad
      M=\sum_{2\le u\mid T/2}uC_u
            =B+2\sqrt B+O(B^{1/4}) .                                \tag{1}
$$
Sums over divisors here use all powers of two in the indicated range. The asymptotic follows by summing $u=8$ and bounding the rest by $T B^{1/8}$. In particular $M/T$ is odd.

**Binary cycle lemma.** A length-$n$ polynomial of signs of order at least $k$ at one must have $n\ge M$. There exists a length-$n$ word of signs satisfying (2) if and only if $n\ge M$. The condition is
$$
    F\equiv (1-X)^k(1+X)^2 D\pmod{X^T-1},\qquad D\in\mathbb Z[X].     \tag{2}
$$
The word for (2) may have negative reflection $f_{n-1-i}=-f_i$. We can use $D\equiv1\bmod2$ on the $T$-cycle. For $n\ge M$ this choice allows a reciprocal lift in grade $n-T$ with parity (6). In the construction the class sums at size four, in order, are
$$
                      (B/4,B/4,-B/4,-B/4).                          \tag{3}
$$

The first cycle bounds $M$ are $24,304,66144,4295099584$. This proves an exact criterion for (2) and an obstruction for ordinary order. Further primes and the ordinary moment equations can obstruct an actual word.

### 2. Necessity

Write $P=(1-X)^k(1+X)^2$. If (2) holds then $D(1)$ is odd because the class sums are odd. Indeed at one modulo two the cyclic class is $U_T=(1-X)^{T-1}$ modulo $(1-X)^T$, and $P\equiv U_T$ there. Here $U_m=1+\cdots+X^{m-1}$.

At each $u\mid T/2$ with $u\ge2$ write $\zeta$ for a primitive root of order $2u$, and $\pi=1-\zeta$. By the cyclotomic norm formula, $\pi^u$ is associated to two. Also $1+\zeta$ is associated to $\pi$ since $-\zeta$ is primitive of the same order. Then $P(\zeta)/C_u$ is a unit times $\pi^{u-1}$. In the reduction modulo two of this cyclotomic ring every unit times $\pi^{u-1}$ equals $U_u(\zeta)$, since the reduction is $\mathbb F_2[X]/(1-X)^u$. Hence the differences of opposite sums on the $2u$-cycle are **all** odd multiples of $C_u$. If $b_u$ is the maximum absolute sum at step $u$ then $b_2=0$ and $2b_{2u}\ge b_u+C_u$. Thus $n\ge Tb_T\ge M$.

Now suppose there is an actual word of order at least $k$ at $n<M$. For $T=8$ this would require $n=8$. For $T\ge16$ we have $M\le5B/4$, directly at $T=16$ and from $M-B\le 2\sqrt B+T B^{1/4}$ for $T\ge32$. Thus $n<2^k$ and $F(-1)=0$. Write $F=(1-X)^k(1+X)G$. Modulo two $G=U_n/(1-X)^{T-2}$ has order one. In particular $G(-1)$ is even and $G(\mathrm i)\equiv1-\mathrm i$ modulo two. Since $k\equiv5\bmod8$, the real and imaginary parts of $F(\mathrm i)$ are both odd multiples of $B/2$. Consequently $n\ge B$, excluding $T=8$.

Since $T=8$ is excluded, the bound $n\le5B/4$ shows that both parts have absolute value exactly $B/2$. Choose the period-four pattern $A$ with its first two entries given by their respective signs and the next two by the negatives. Then $\sum A_i f_i=B$ and $\sum|f_i-A_i|=n-B$. The alternating sums of both lists vanish. Using centered indices, and bounding the alternating first sum of the pattern by $n$ by four-site blocks, gives
$$
                 |F'(-1)|\le n+n(n-B)/2 < B^2/4=2^{k+1}.
$$
But $F'(-1)=2^kG(-1)$. Thus it vanishes too, forcing (2), a contradiction. This argument also shows that any ordinary solution at $B\le n\le5B/4$, $T\ge16$, has order exactly $k$ by the binary multiplicity bound. After negation if necessary it has (3), since $D(\mathrm i)\equiv1\bmod2$ and $P(\mathrm i)=-(1+\mathrm i)B/2$.

### 3. Keeping the peak

Start at $u=4$ with (3), using $D=-1$. We work with integer polynomials reduced on the current cycle. At every step $D$ is symmetric under inversion and $D\equiv1\bmod2$. The sums $S=PD$ have negative reflection in grade $-1$ on this cycle. Indeed reversal of $P$ in grade $T-1$ negates it. The induction conditions are
$$
 u b_u=\sum_{2\le w\mid u/2}w C_w,\qquad
 \#\{i:|S_i|=b_u,\ i\equiv l\bmod4\}=1\quad(0\le l<4).            \tag{4}
$$
All other magnitudes are at most $b_u-C_{u/2}$. These hold initially. Call the four maximizing sites peaks.

First extend $D$ to a symmetric integer list at $2u$ with the same parity and the same projection of $PD$ at $u$. If needed, add two on every even site of the $u$-cycle to make the value at $u/2$ divisible by four. This addition is killed by $P$ since it is supported in frequency at $1,-1$. Split the midpoint value equally at $\pm u/2$, and use the original values at $-u/2<i<u/2$ with zero elsewhere. This is the provisional $D$.

At a primitive $2u$th root write
$$
                 PD/C_u=\sum_{0\le i<u}d_i\zeta^i .
$$
Each $d_i$ is odd and $d_i=d_{u-1-i}$ by negative reflection. We may replace this list by $a$ if
$$
                 (a-d)(\zeta)\in 4\pi^{u-3}\mathbb Z[\zeta].         \tag{5}
$$
In fact adding $2 A_u H$ to $D$ with $A_u=1+X^2+\cdots+X^{u-2}$ preserves the earlier sums and parity. It changes the displayed evaluation by an arbitrary multiple of $2 A_u(\zeta)P(\zeta)/C_u$. As $A_u(\zeta)=2/(1-\zeta^2)$ this generates exactly the ideal in (5).

On each peak index require $a_i=1$ or $-1$, choosing the sign congruent to $d_i$ modulo four. This prescribes the bit $(a_i-d_i)/4\bmod2$ on the four classes modulo four. Extend those bits with period four to the whole list. They are symmetric under $i\mapsto u-1-i$, hence the four-term block has even weight. Its repetition modulo two is divisible by $(1-X)^{u-3}$, since the repeat factor gives $(1-X)^{u-4}$ and the block gives one more power. As two is divisible by $\pi^u$, this realizes (5). Explicitly take on **every** index the representative from $\{\pm1,\pm3\}$ congruent to $d_i$ plus four times that bit modulo eight. This produces the chosen values on the peaks, and the full list is symmetric.

Now take the correction in (5). The new $D$ on $2u$ is symmetric under inversion. At roots of order at least four this follows by the symmetry of the prescribed differences and the previous sums, since $P$ is nonzero there. At $1,-1$ inversion fixes the inputs. The split above $i$ has values $(S_i\pm C_u a_i)/2$. Each peak gives just one new maximum of magnitude $(b_u+C_u)/2$, and the other magnitude is smaller by $C_u$ since $b_u\ge B/u>C_u$ for $u\ge4$. Away from a peak, the new magnitude is at most
$$
                  (b_u-C_{u/2}+3 C_u)/2
                  \ \le\ (b_u-C_u)/2
$$
by $C_{u/2}/C_u=2^{T/u}\ge4$. The new peaks still give all four residues modulo four. This proves (4) throughout.

### 4. Attainment and the parity of the lift

At $T$ the sums are odd by reduction modulo two. For $n\ge M$ the classes have the common odd size $n/T$ and the sums fit. Choose signs in one class of each reflected pair and use negative reversal for its mate. No class is fixed. To lift $D$ reciprocally, first normalize its midpoint as before and use the same symmetric representatives in $[-T/2,T/2]$. Translate by $(n-T)/2$, a multiple of $T$, to get grade $n-T$ with its only odd coefficient at the middle. Here $M\ge2T$. For literal parity $D\equiv1\bmod2$ one uses the unshifted list on the $T$-cycle. For a reciprocal polynomial, one can instead arrange
$$
                D\equiv U_{n/T}(X^T)\pmod2                         \tag{6}
$$
by the following operation. Subtract the odd multiple $(n/T) X^{(n-T)/2}$ and add $U_{n/T}(X^T)$. The change vanishes on the $T$-cycle.

## Part C. The largest odd cost and a common realization

### 1. Computing the correction

Let $T=2^{\nu_2(n)}=2^v$, $k=T-3$ and $15\mid n$. Use $B=2^{T/2}$ and
$$
      M=\sum_{2\le u\mid T/2}u\,2^{T/u-1}.
$$
We seek a word $f$ of signs at positions $0,\ldots,n-1$ with $F=\sum f_j X^j$ divisible by $(1-X)^k$, or of exact order $k$. Either require $f_{n-1-i}=-f_i$, or allow arbitrary signs, or forbid both reflections. Use the paired test in the first case only.

Read the list
$$
                              7,\quad11,\quad13,\quad9,\quad17.   \tag{1}
$$
If every entry divides $n$, put $Z=M$. Otherwise use the **first** entry $d$ missing from $n$, of base $p$. Take $q$ the largest power of $p$ at most $4k$. Write $N_r=\#\{0\le i<n:i\equiv r\bmod q\}$ and $\Phi_j$ for the cyclotomic polynomial. Put
$$
 \begin{split}
 C_p(n,k)&=\min\sum_{r=0}^{q-1}|S_r|,\qquad
                  Z=B+C_p(n,k),\\
 S&\in(1-X)^k H_p\mathbb Z[X]/(X^q-1),\qquad S_r\equiv N_r\pmod2,\\
 H_p&=\Phi_p^2\ \ (p=3,5),\qquad H_p=1\ \ (p\ge7).
 \end{split}                                                       \tag{2}
$$
For the paired test impose $S_{n-1-r}=-S_r$ on the cycle. No capacity bound is needed. The definition at five is for the proof only.

**Cyclic comparison.** At all sufficiently large $v$, the two implications
$$
     n< Z-8k\quad\Longrightarrow\quad\text{no},\qquad
     n>Z+k^{20000000}\quad\Longrightarrow\quad\text{yes}             \tag{3}
$$
hold for each of the six requests. When $Z=M$ use $n<M$ for the negative implication. If (1) gives $d$, then $Z-B$ has size $p^{k/\phi(d)}$ up to constant factors. More precisely, for $d=p$ put $k=(p-1)e+i$, $1\le i<p$. Then
$$
          Z-B=p^e \min\sum_{r<p}|v_r|+O(k^C p^{k/\phi(p^2)}),          \tag{4}
$$
where the minimum is over integral vectors with sum zero, parity of the primary sizes at step $p$, the same signed pairing rule and $(1-X)^i\mid v(X)\bmod p$. At $d=9$,
$$
             Z-B=6\cdot3^{\lfloor(k+1)/6\rfloor}
                         +O(k^C3^{k/18}).                          \tag{5}
$$
Here $C$ is an absolute constant. The complete value $Z$ is computable at bit cost $2^{O(\log^2 k)}$ times a polynomial in the input bits. In particular (3) leaves at most a polynomial in $k$ lengths at each such order across all flags, listable at this cost. The onset and the answers between the tests are not specified.

### 2. Component bounds

Use $q_p$ for the power specified in §1 at each of $p=2,3,5,7,11,13,17$. For each odd prime use (2), even when it does not win in (1). We record the simultaneous lifting details.

A starting polynomial divisible by $(1-X)^kH_p$ with the required parity and negative reversal exists by lifting the quotient of $U_n=1+\cdots+X^{n-1}$ by this product modulo two by its binary coefficients. The division is valid since $T>k$ and $3,5$ divide $n$ with multiplicities of the corresponding root sets at least $T$ in $U_n$ modulo two. On the cycle we may equally start with the extra factors $\Phi_p$ if $p\mid n$, $p\ge7$, or $\Phi_9$ if $p=3$ and $9\mid n$. In each use the factors for that prime only. This makes all evaluations below the first possible scale vanish.

We use the interpolation of IX-A §7 with the extra fixed factors. On the adjustable primitive orders $w$ above those set to zero, the fixed product of factors divides an integer
$$
                      L=p^{\lceil k/\phi(w_0)\rceil+O(1)}
$$
in the respective rings, $w_0$ the first adjustable order. Indeed $1-\zeta$ is associated to a uniformizer with $p$ a unit times its $\phi(w)$th power, and each strictly lower factor divides $p$. To change the values by $4q_p L$ times evaluations of an integer polynomial, prescribe the corresponding multiplier changes after division by the product, taking zero on the fixed orders and at one. Inverse Fourier interpolation gives an integer list divisible by four by the trace formula. One can average with reversal on the multiplier when required. For simultaneous rounding, prescribe the negative of the current values divided by $4q_p L$ on the adjustable orders and zero elsewhere, transform to a real vector and round to integers. This leaves all adjustable conjugates $O(q_p^2L)$ in absolute value. The total cost in (2) is therefore $O(k^C L)$. The same argument applies when a low projection has been fixed and must be left unchanged.

In particular five costs at most $k^C5^{k/20}$, and three at most $k^C3^{k/6}$ or $k^C3^{k/18}$ if $9\mid n$. At any of the larger primes the comparison is with $p^{k/(p-1)}$ or, when $p\mid n$, at most $k^C p^{k/(p(p-1))}$. A missing $d$ forces cost at least $p^{k/\phi(d)}$ by the norm and parity. Indeed if the projection vanished at this order, its reduction would vanish at a primitive $d$th root modulo two, contrary to $d\nmid n$. Thus in decreasing order above $2^{k/4}$ the only possible leading scales are precisely (1). The order comes from comparing powers of integers, including $3^{1/6}>17^{1/16}>2^{1/4}>19^{1/18}$. By Part B (1),
$$
                 M-B=2\sqrt B+O(B^{1/4}).
$$
Hence $Z-B$ equals the **maximum** of $M-B$ and the six odd costs.

### 3. Leading coefficients

At $d=p$ projection to step $p$ gives exactly the multiples $p^e v$ in (4) by the following cyclic calculation. For any odd prime $p$ and sum-zero integer list $S$, membership in the cyclic ideal generated by $(1-X)^k$ at size $p$ is equivalent to divisibility of $S(\zeta)$ by $(1-\zeta)^k$ at a primitive $p$th root. Indeed lift the quotient to an integer polynomial and use equality also at one. With $k=(p-1)e+i$, $1\le i<p$, division by $p^e$ at $\zeta$ first gives congruence of the entries modulo $p^e$ by the relation $U_p(\zeta)=0$. Write $S=cU_p+p^e V$. The residual divisibility at $\zeta$ gives $p\mid V(1)$, so $0=pc+p^e V(1)$ forces $p^e\mid c$. After division the remaining order condition is exactly the one modulo $p$ in (4), since $\Phi_p$ reduces to $(1-X)^{p-1}$ there. The minimum is over a nonempty finite search after bounding the cost by $p^2$. For example multiply by $p$ a balanced signed choice on the odd classes, opposite on reflected pairs. The fixed class has even size by parity. We give the lifting details also for $d=9$, with $A=(1-X)^kH_p$.

On the $q_p$-cycle take any integer lift of the desired projection in the image of $A$. For pairing add its negative reversal to itself and divide by two over $\mathbb Z_{(p)}$. The resulting rational list has the right projection and, when requested, the right symmetry. In each fiber of the small projection round to the required parities while retaining the whole list modulo an arbitrarily high power of $p$. Use paired rounding between exchanged fibers, and in a fixed fiber use opposite pairs and zero at its fixed point, whose parity is even. For unrestricted rounding choose all but the last and then use the sum. In every case the target sum has the required parity. When $H_p=\Phi_p^2$, vanishing in the primary classes already follows from the prescribed projection. The whole image has $p$-power index in the integer lists with those zero primary sums (or total zero for $H_p=1$). Indeed at each order where $A$ is nonzero one can divide a sufficiently high $p$-power by $A$, and take zero on the remaining components. Multiplying the inverse transform by $q_p$ suffices for integrality. The averaged list also has a localized multiplier obtained by averaging the old multiplier with its reversal. Test membership by reducing these localized equations modulo the high power times $q_p$, which clears every possible obstruction in that integer subgroup. Thus the new list is in the image. Now round the higher frequencies by §2, keeping the small projection. For a paired sum list the changes can be averaged at the level of the list, with no restriction on the initial multiplier. This proves (4).

At $d=9$ the image of $(1-X)^k\Phi_3^2$ consists exactly of the lists with zero sums at step three and primitive evaluation divisible by $(1-\zeta)^{k+4}$ in $\mathbb Z[\zeta]$ for $\zeta$ primitive of order nine. Indeed divisibility there gives the multiplier and the lower evaluations all vanish. Conversely the value of $\Phi_3$ is associated to $(1-\zeta)^2$. Write the list as $(1-X^3)L$ with integer entries on the cycle. The condition on $L(\zeta)$ is divisibility by $(1-\zeta)^{k+1}$. Write $D=3^{\lfloor(k+1)/6\rfloor}$ and $i=k+1\bmod6\in\{0,2\}$. Removing multiples of $\Phi_9$ in $L$ shows that the original list has all entries divisible by $D$. In each group $r,r+3,r+6$, $r=0,1,2$, exactly two entries must be odd. Thus the cost is at least $6D$. Take in each group $D$ times $(1,-1,0)$ for $n\equiv6\bmod18$ or $(0,1,-1)$ for $n\equiv12\bmod18$. These are paired. The corresponding $L/D$ is $1+X+X^2$ times a monomial, so supplies both possible extra powers. Now use the full lift and higher rounding. This proves (5).

### 4. Necessity for words

Suppose $n<Z$ and a word exists. We have $Z=B+o(B)$ by §2. By Part B §2, $n\ge M$, and the word has the class sums in Part B (3) up to negation. Orient it so those signs hold. Use $A_i=1,1,-1,-1$ periodically. Then
$$
                         \sum_{i<n}|f_i-A_i|=n-B.
$$
On every odd residue progression the sum of these pattern entries is bounded by two. Project onto $q_p$ for the first missing order. If $d=p$ we obtain (2) with cost at most $n-B+2q_p$.

For $d=9$ the word is divisible by $\Phi_3$. Otherwise the norm at a primitive cube root gives $n\ge3^{k/2}>Z$. If its derivative there is nonzero, at a primitive cube root $\omega$ it has magnitude at least $3^{k/2}$ by factoring out $(1-X)^k$ and taking the norm of the remaining algebraic integer. On the other hand
$$
                  |F'(\omega)|\le O(n)+n(n-B).
$$
The pattern term has bounded partial sums before weighting, by period twelve. Here $n-B<C_3(n,k)=O(3^{k/6})$ by (5), and $2^{1/2}3^{1/6}<3^{1/2}$. This excludes that derivative. The projection therefore gives (2) also in this case. Since $q_p\le4k$, the negative assertion follows.

### 5. Realizing the upper comparison

We construct a full pass as in Part A. For the trial length
$$
                              y=Z+k^6
$$
we have $B\le y\le(1+3\delta)B$ eventually by §2. Use the polynomials
$$
     P=(1-X)^k(1+X)\Phi_3\Phi_5,\qquad V=\prod_p U_{q_p}.
$$
We meet Part A (2) and Part A (3) with a function constant in time.

For an odd prime take an attaining list in (2). Write it as $(1-X)^kH_p H$ on its cycle. Require $PG$ to have these evaluations. In the quotient by $U_{q_p}$ cancel the common factors before dividing out the remaining factors of $P$, which are units by the cyclotomic resultant at different bases. At $p=3,5$ this puts a factor $\Phi_p$ in $G$ so the derivative of $PG$ vanishes there. The parity $G\equiv U_n/P$ in this quotient modulo two follows from parity of the list at every order where $P$ does not vanish modulo two. In the other components both sides vanish by $T>2$ and $p\mid n$. This suffices since $q_p$ is odd and $X^{q_p}-1$ is separable modulo two. For pairing $G$ has ordinary reversal in grade $n-1-\deg P$, as seen at each nonidentity root, using the zero component too.

For two use $P_2=(1-X)^k(1+X)^2$ and the reciprocal lift $D$ of Part B (6). In the quotient by $U_{q_2}$ set
$$
                 G=(1+X)D/(\Phi_3\Phi_5).
$$
This has the required reversal and parity by Part B (6). Its product by $P$ has zero derivative at $-1$. Here $q_2=2T$. At the single new order $2T$ apply the rounding of §2 or IX-A Lemma 5 to $G$, preserving it at all smaller orders. Indeed $P$ at that order divides two since the binary exponent is $k+1<T$. Thus we can leave each new evaluation of $PG$ of magnitude at most $4q_2^2$. Combine the choices by the integral Chinese remainder theorem on $V$.

For each prime take the mean-zero real function $g_p$ on its cycle whose normalized Fourier evaluations are those of $PG$ away from one. At odd $p$ this is $q_p S$. At two write $g=g_2$. The values inherited from the $T$-cycle are $T$ times its class sums, of absolute value at most $M$, repeated twice. Consequently
$$
           |g|\le M+4q_2^3\le y,\qquad
           \mathbb E g=0,\qquad \mathbb E A g=B ,                 \tag{7}
$$
where $A$ is the four-term pattern, and the last identity uses Part B (3). Averages at each prime are uniform. The combinations of labels are independent under the uniform law on the product period $J$ in Part A.

Write $L=y-B>0$ and $D_a=y-A_a g(a)\ge0$ for a binary label $a$. Then
$$
 \mathbb E(D_a\mathbf1_{A_a=1})=\mathbb E(D_a\mathbf1_{A_a=-1})=L/2 .
$$
For each odd $p$ put $c_p=\mathbb E|g_p|=C_p(n,k)\le L$. At sign $\sigma=\pm1$ set
$$
                 h_{p,\sigma}(x)=
                \frac{L-c_p+2\max(0,-\sigma g_p(x))}{L}.
$$
These are nonnegative, of mean one and at most $1+2q_p$. Define the single function on all labels by
$$
           y f(a,(x_p))=A_a\left(y-D_a\prod_{p>2}h_{p,A_a}(x_p)\right).
                                                                      \tag{8}
$$
By nonnegativity in (7), $\max D_a\le q_2 L$. The whole product times $D_a$ is bounded by a fixed polynomial in $k$ times $L$, which is $o(B)$ by the strict exponents in §2. Hence $|f|\le1$. Averaging $yf$ conditionally on $a$ gives $g(a)$, and conditionally on $x_p$ gives $L(h_{p,-}-h_{p,+})/2=g_p$. This explains the maximum instead of adding the odd costs.

The overall mean is zero, so every ordinary time moment vanishes. At the roots of the three charged orders both the mass and the first moment vanish, as required by the extra zeros of $PG$. Thus Part A (3) holds with the correct normalizations. Finally $n>Z+k^{20000000}$ puts $y<n-H$ for Part A (1), since $H=J(4k)^{10^7}$ with $J\le(4k)^7$. The transfer lemma proves exact existence with either prescribed reflection or neither. No actual realization of the minimizing lists at $n$ is asserted.

### 6. Computation

For $d=p$ apply IX-H Theorem 1 with target zero, rotating the fixed residue to zero for negative reflection. For $d=9$ use IX-G with two moments at every leaf. The extra $\Phi_3^2$ is equivalent, in addition to the global equations, to the vanishing of the total and first sum in each primary of step three. This follows by Fourier inversion at the cube roots for the polynomial and its logarithmic derivative. Integer lists just need a lift over $\mathbb Z_{(3)}$. The index argument of §3 recovers integral membership.

Require integer pairs $(x,z)$ at the leaves, with $x$ the total and $z$ the raw first sum. In negative reflection use **twice** the lift, so the primary pairs are still zero, the leaf tests become $x\equiv2N_r\bmod4$, and divide the final cost by two. This avoids any integrality issue on averaging an integer lift with its negative reverse. Conversely the leaf sums after halving are integers, and the equations hold over $\mathbb Z_{(3)}$. The reflected mate of a doubled pair is
$$
                         (-x,z-(n-1)x).                              \tag{9}
$$

We adapt IX-G §§6–7 and IX-H §§2–3. Use the states of IX-G with $r=2$, and base congruence modulus four (two suffices without pairing). Impose zero pairs on the primary vertices when gluing at the root. Conditional on the state at a vertex below the root, the first sum $z$ admits every value in its incoming residue, with no change in cost for any fixed admissible $x$. Indeed a multiple of the incoming step can be added to the moment of degree one on any one leaf, changing no degree-zero total, by IX-G (5) along the path. On exchanged subtrees use a joint state and carry the mate by (9), as the steps on the two subtrees agree. Similarly an allowed change of $x$ on a leaf can be carried to its mate including the extra first sum in (9). At a fixed vertex $x=0$ and $z$ can be shifted on the fixed leaf, since (9) fixes every $(0,z)$. These statements apply before the primary constraints are imposed. Thus for paired charges one still combines on the first member of each exchanged pair as in IX-H and doubles the cost. At a fixed vertex the pair costs add with zero total, and the first sum residue is checked by the ordinary compatibility condition. A fixed child can absorb the remaining first sum exactly.

Only the scalar total $x$ therefore needs the absolute-value tables in IX-H (4). Child shifts in $z$ do not affect those tables, and fixed primary sums are evaluated exactly at the root. All the state and work bounds of IX-G and IX-H are unchanged in order. At a given $k$ the arithmetic data depend on $n$ only modulo twice the product of the seven powers $q_p$ (for the costs, use the cyclic condition). This modulus is polynomial in $k$. The length restrictions, including the exact binary part, also depend only on this residue. Listing the possible undecided lengths in (3) per residue costs only a polynomial as $k$ grows, with the exponent in (3) fixed. This proves the claimed bit bound.

## Part D. Reaching the first length

### 1. Locating the first multiple

Let $T=2^v$, $k=T-3$ and $2^{\nu_2(n)}=T$. Put
$$
   Q=9\cdot5\cdot7\cdot11\cdot13\cdot17=765765,\quad
   M=\sum_{2\le u\mid T/2}u C_u,\quad C_u=2^{T/u-1},\quad B=2^{T/2}.
$$
Write $h_v$ for the least nonnegative solution of
$$
      2h_v\equiv-\sum_{i=1}^{v-1}2^{2^i-i-1}\pmod Q .                 \tag{1}
$$

**Endpoint assertion.** For sufficiently large $v$, among lengths divisible by $Q$ with this exact dyadic part, a sign word of order at least $k$ at one exists exactly for $n\ge M$. Among **all** lengths of this exact dyadic part, the first is
$$
                              M+2T h_v .                            \tag{2}
$$
We prove this for all six requests.

Indeed $M/T$ is the sum in (1), by putting $u=T/2^i$, and is odd. For $v\ge3$, $h_v$ has period 120 and
$$
                              h_v\ge30711.                         \tag{3}
$$
For the small computation use $2^{120}\equiv1\bmod Q$ and take $a_i=2^{(2^i-i-1)\bmod120}\bmod Q$. Since $2^{i+120}\equiv2^i\bmod 120$ for $i\ge3$, only 120 terms from $i=3$ are needed. Their sum is zero modulo $Q$, and scanning the 120 values from $v=3$ gives minimum 30711 at $v=111$.

The lower bound $M$ holds at every length here by Part B. For $M\le n\le M+2T h_v$ we must have $15\mid n$ by the basic norm bound. Otherwise at a missing $p=3,5$ the nonzero value at a primitive $p$th root (nonzero by reduction modulo two) forces $n\ge p^{k/(p-1)}$. If $15\mid n$ but $Q\nmid n$, Part C (3)–(5) exclude the interval because each missing scale is exponentially larger than $M-B$. With $Q\mid n$, Part C also gives sufficiency above $M+k^{20000000}$. It therefore remains to give signs when
$$
     n=M+2T h,\qquad Q\mid n,\qquad 30711\le h\le k^{20000000}.      \tag{4}
$$
Here $n=B+o(B)$ and all words of order at least $k$ have exact order $k$ by Part B §2.

### 2. The four progressions

Use $x=1-X$, $P=x^k(1+X)^2$, $m_0=n-1$ and denote reversal in grade $l$ by $R_l H=X^l H(X^{-1})$. A lift will be an integral Laurent polynomial $H$ with
$$
             P\mid H,\qquad R_{m_0}H=-H,\qquad H\equiv U_n\pmod2,\qquad
             U_j=1+X+\cdots+X^{j-1}.                                \tag{5}
$$
Start with the lift $PD$ of Part B §§3–4. Put
$$
         t=2^{\lfloor v/3\rfloor},\quad d=T/t,\quad m=n/d,\qquad
         i=r+dj,\quad 0\le r<d .
$$
Each progression has $m$ sites. Freeze the four progressions at which the absolute class sum at step $d$ is largest. The remaining progressions are called active in this part. Reversal exchanges progressions and preserves both sets.

Measure flips from the repeated pattern $(1,1,-1,-1)$ of Part B (3). On each class at step $T$ we have at least $h$ flips. On each frozen progression the **total** number of flips is at most $k^C2^t$. Each active class at $T$ has at least $2^{2t}/k^C$ flips. Moreover in each of the four residues modulo four we can mark one active progression with this last bound improved to $2^{T/4}/k^C$ on all its classes, marking together with mates. Throughout $C$ denotes a sufficiently large absolute constant and can increase.

To see this, write $b_a$ for the peak at step $a$. Above a class at step $a\ge4$, the sum on a descendant at $T$ is the parent sum times $a/T$, up to error
$$
             3\sum_{a\le u\mid T/2}u C_u/T                           \tag{6}
$$
by the split formula of Part B §3. The contribution inherited from step four dominates, proving all the signs of the sums agree with the baseline. The opposite counts are ample, of order $n/T$. At a maximum at $d$ the total count follows from $d b_d=M-\sum_{d\le u\mid T/2}u C_u$. For any other class at $d$ use the gap $C_{d/2}$ in Part B §3. Even after multiplying by $d/T$, this gap dominates (6). For the marked classes start at step eight with the nonmaximizing class in each residue modulo four and gap $C_4$. This proves all assertions. The estimates absorb (4) since $t\asymp k^{1/3}$.

### 3. An integral interpolation bound

In the rank $k$ ring
$$
     \Lambda=\mathbb Z[X,X^{-1}]/\big(x^{k-1}(1+X)\big)
$$
use the additive subgroup $E$ generated by the monomials on all active progressions. It is stable under $Y=X^d$ and its inverse. We need
$$
 \begin{split}
 D=\Lambda/E&\text{ is a finite 2-group},\qquad
 \dim_{\mathbb F_2}D/2D\le4t,\\
           2^A D&=0,\qquad A=64t\lceil\log_2(2T)\rceil .             \tag{7}
 \end{split}
$$

Over the rationals or at an odd prime the ring splits into the ordinary Taylor ring of rank $k-1$ and evaluation at $-1$. The first factor is spanned by $k-1$ consecutive terms of one progression, by the Vandermonde calculation of IX-B Lemma 2. All terms there have the same value at $-1$, a constant times their value at one. One additional active monomial of the other parity therefore spans the missing direction. This proves the first assertion. At most $4t$ of the first $k$ powers are missing, proving the second.

First interpolate a missing column among those powers in the ordinary Taylor ring alone, using the first $k-1$ active indices. They fit in $[0,L]$, $L=T+12t$, with at most $4t+4$ inactive indices in that interval for large $T$ since $12t<d$. The numerator and denominator comparison of IX-B Lemma 2 loses at most $(4t+6)\lceil\log_2(2T)\rceil$ binary digits. Explicitly, on $[0,L']$ ending at the last chosen index the numerator of each Lagrange coefficient at a missing $j$ is $j!(L'-j)!$ up to sign and omission of at most $4t+5$ factors. The denominator divides $L'!$. Use $\nu_2\binom{L'}j\le\lfloor\log_2 L'\rfloor$. If $j>L'$, use the interval ending at $j$ instead. Clear those powers of two, working over $\mathbb Z_{(2)}$. The remaining discrepancy at $-1$ is a multiple of $2^{k-1}$ there, by ordinary divisibility.

Here is an active column combination that covers that discrepancy at small further cost. Write $\theta=X\,d/dX$ and take
$$
        W=\prod_{\substack{0\le b\le L\\ b\bmod d\ \mathrm{frozen}}}
                         (\theta-b)^2\ (1-X)^L .
$$
Its coefficients vanish at every missing index. It is divisible by $x^{k-1}$ since applying $\theta$ lowers the order by at most one. At $-1$ all nonzero terms are positive and
$$
                    0<W(-1)\le 2^L L^{8t+8}.
$$
Thus the extra cost is at most $L-(k-1)+(8t+8)\log_2 L$ digits. Together these are below $A$, and odd denominators do not matter in the 2-group. This proves (7).

### 4. Installing signs on the frozen sites

We adapt IX-B Lemmas 3 and 4 to the extra factor $1+X$. The operator $Y-1$ is nilpotent on $\Lambda$, since $d$ is even. Also $X^T=1$ modulo two there. The kernel of $E/2E\to\Lambda/2\Lambda$ has dimension at most $4t$ by (7) and equality of the ranks. Thus $(Y-1)^{5t}=0$ on $E/2E$ and $Y^{8t}=1$ there. For binary powers $u\ge T$, $(1+X^u)/2$ is an integral automorphism on $\Lambda$, and for $u\ge8T$ on $E$. Use integrality modulo two followed by unipotence over the rationals.

Consequently, when splitting a class $i$ at $u$ into two at $2u$, add
$$
          2(1-X^u)\big(2X^i-(1+X^u)J\big)
$$
and subtract its reverse. Choose $J$ so the parentheses vanish in $\Lambda$. Then (5) holds since $1-X^u$ contains $x(1+X)$. At $u\ge8T$ and active $i$ we can use active support only. This changes the two sums by $4,-4$ and does the paired operation on the mate. Apply it first on the full grid at $u=T,2T,4T$, balancing the child flip counts to within two. The counts stay within two of proportional subdivision of the initial counts, so by (3) all classes at $8T$ have positive counts.

For each of the two frozen pairs choose one representative $r$. On that progression place flips giving its counts at $8T$, with one reserved at $r+db$ for $0\le b<4t$ and remaining flips at the far ends of the respective classes. Each reserved flip can advance by $8T j$ for every $0\le j<2^A$, since $A=o(k)$ and the total number of flips there is at most $k^C2^t$. Write $P_r$ for the signs on this progression alone with zero elsewhere and $H_r$ for the current lift restricted to the progression. Then
$$
                      W_r=\frac{P_r-H_r}{2(1-X^{8T})}
$$
is integral Laurent on that progression by (5) and the equal class sums.

Let $D_r$ be the subgroup of $D$ generated by the images of $X^rY^b$ for all integer $b$. It has dimension at most $4t$ modulo doubling by counting the subgroup killed by two, as in IX-B §7. Thus $Y^{4t}=1$ there modulo two by nilpotence. The first $4t$ generators span modulo two and $Z=Y^{8t}$ acts as the identity modulo four. Moving a reserved flip by $8T\cdot2^a$ from its current shift $8T j$ changes $W_r$ by
$$
              \pm X^rY^b Z^j U_{2^a}(Z)
                 \equiv 2^a X^rY^b \pmod{2^{a+1}D_r}.
$$
Use the product of the $a$ factors $1+Z^{2^l}$, as in IX-B (19). Hence successive choices of subsets put $W_r$ in $2^A D_r=0$. Now subtract from $W_r$ an active representative of its class in $\Lambda$, multiply by $2(1-X^{8T})$, add to $H$ and subtract the reverse. This installs the frozen pair, preserving (5), the profile at $8T$ and every other frozen progression. Treat both pairs.

Finally split the active labels alone to size $dT$. The uniform error of two in the proportional flip counts still holds, so both active lower bounds of §2 survive with larger $C$. This finishes the binary part of the lift.

### 5. Odd totals

For $p\le 2k$ prime let $q_p$ be its largest power at most $2k$, so $q_2=T$. In each active progression we prescribe totals of $H$ at $j\bmod q_p$. At two these are already fixed by §4.

At each odd $p$ use the construction of Part C §2 or IX-B §9 to give an integral list on the global $q=q_p$ cycle with the required parity and negative reversal. Require an integral lift of this list divisible by $x^k$, also by $\Phi_p^2$ at $p=3,5$. We can keep the list entries at most
$$
                        k^C 19^{k/18}=o(2^{T/4}/k^C)                \tag{8}
$$
for any fixed polynomial losses. Indeed at three include $\Phi_9$ too, and for $7\le p\le17$ include $\Phi_p$. All starting zeros are possible by $Q\mid n$ and the binary multiplicities. At the next available order the rates are at most $3^{1/18},5^{1/20}$ or $p^{1/(p(p-1))}$ respectively. For larger primes use IX-B (22) or the same rounding, bounded by the rate at 19 since $\log p/(p-1)$ decreases. The factors from the cycle lengths and rounding are polynomial uniformly in $p$.

Allocate these lists to active progressions as in IX-B §10. Use sums $A_r=\sum_j H_{r+dj}$ from the binary profiles, respect parity and negative reversal, and retain the actual frozen signs. On each active progression round near $A_r/q$, keeping the sum and reflecting on the mate. The coefficient errors cost at most a polynomial. In the full projection the additional error from the frozen signs is $O(k^C2^t)$, by the number of flips from a constant on each of them. As $d$ is a unit modulo $q$, assign the remaining even discrepancy to one marked pair, compensating the row sum at the reversal-fixed residue. Thus all targets differ from $A_r/q$ by at most $k^C$, except for the marked pair where (8) suffices with a larger $C$.

We may install any such active targets having the specified global list, row sums, parity and pairing. Use IX-B Lemma 5 with $\Lambda,E$ as in §3. Here are details accounting for the new factor. Write $u=d\prod_{p'\ne p}q_{p'}$. The changes divided by two are induced by $(1-X^u)D_1$ with $D_1$ on active positions, reciprocal in grade $m_0-u$. Take differences on each $q$-cycle and use reflected representatives. In $\Lambda$ divide $D_1$ by the reciprocal operator $V=X^{-u(q-1)/2}U_q(X^u)$. The operator is $q$ plus a nilpotent since $u$ is even, so the possible denominators are at $p$. At $p$ split the ring as in §3. In the ordinary component, both global lists being cyclic multiples of $x^k$ gives
$$
         2(1-X^u)D_1\in (x^k,1-X^q).
$$
Divide by $x$ and use the units $U_u(1)=u$ and $(U_q(X^u)/U_q(X))(1)=1$ in the localized Taylor ring, as in IX-B (26). At $-1$ we have $D_1(-1)=0$ by reciprocity in odd grade. Thus the quotient is integral. It belongs to $E$ by (7), since multiplication by $q^k$ already gives an active representative using the finite geometric series. The same series gives a reciprocal representative after this odd multiplication. Adding a representative and its reverse does so after multiplication by two. Combine by coprimality to obtain a reciprocal active representative $D_2$ of the quotient. Add
$$
                 2(1-X^u)(D_1-VD_2)
$$
to the lift. The factor and membership in $\Lambda$ preserve (5), and the subtracted term uses steps divisible by $uq$ in the difference, leaving the intended totals at $q$. All other labels and the frozen progressions are unchanged.

### 6. Matching three first derivatives

We already have a double zero at $-1$. We next give $H$ a double zero at primitive orders three and five. Both adjustments can be made without increasing the order of the costs in §5.

At each $p=3,5$ put $\zeta$ primitive of that order, $q=q_p$, $\pi=1-\zeta$, and work in $\mathbb Z[\zeta]$. After §5 we have
$$
                  \theta H(\zeta)\in 2q\pi^{k-1}\mathbb Z[\zeta].
                                                                    \tag{9}
$$
In fact subtract the lift of the global list in §5 having both zeros at $p$. The difference is divisible by $x^k$ and $1-X^q$, hence by $x^{k-1}(1-X^q)$. This gives the odd factors. Parity (5) gives the two since $U_n$ has a multiple root there modulo two. Also $\theta H(\zeta)=\zeta^{m_0}\overline{\theta H(\zeta)}$.

First arrange divisibility in (9) by **another $d$**. We may change the individual targets of §5 while keeping the global lists. Choose two consecutive active progressions $r,r+1$ on one side of the midpoint in $[0,d-1]$. In labels $i\bmod q$ add $2e_i$ on the first, $-2e_i$ on the second, and take negative reversal on their mates. Use integers with $\sum e_i=0$. Reinstall this modulus by §5. For $E_0=\sum e_i\zeta^i$ the change of $\theta H(\zeta)/2$ is
$$
                    -E_0-\zeta^{m_0}\overline{E_0}\pmod d.          \tag{10}
$$
Indeed the index multiplier is constant modulo $d$ on each progression. The contribution with factor $m_0$ on reversing cancels by the zero combined changes at each original label. This calculation applies to every lift of these changes since coefficients change by even integers. Other moduli retain their individual targets, hence retain $\theta H/2$ modulo $d$ at their respective roots.

Every target $z=\zeta^{m_0}\bar z$ modulo $d$ is of the form $E_0+\zeta^{m_0}\overline{E_0}$ there. Use $E_0=az$ with $a=-\sum_{j=1}^{(p-1)/2}\zeta^j$ satisfying $a+\bar a=1$. The sum-zero lists attain every $E_0$ modulo $d$ since $\pi$ is a unit modulo $d$. Take a polynomial for $E_0/\pi$ with coefficients reduced modulo $d$, and multiply by $1-X$. This costs only $O_p(d)$ in each target. Apply (10) at both primes. Since the odd factors of (9) remain, we now have
$$
                   \theta H(\zeta)\in 2d q\pi^{k-1}\mathbb Z[\zeta]. \tag{11}
$$

To finish, take an active $r$ and use the polynomial
$$
 L_p=X^r(1-X^{dT})(1-X^d)^{k-1}
        \Phi_{p'}(X^d)\prod_{\substack{\ell\le2k\\\ell\ {\rm odd\ prime}}}
                          U_{q_\ell}(X^d),
          \qquad \{p,p'\}=\{3,5\}.
$$
It is supported in one active progression, is divisible by $P$, has zero totals on that progression at every prescribed modulus, and has a double zero at $p'$. At $\zeta$ its Euler derivative $\theta L_p(\zeta)$ is $d q\pi^{k-1}$ times a unit. Here the differentiated factor is $U_q(X^d)$, its denominator cancels against $1-X^{dT}$ up to $U_T(\zeta^d)$, and all other factors apart from the indicated powers are units. This uses that the indices $T,q_\ell$ for $\ell\ne p$ are prime to $p$, as is $p'$.

Add $2L_p A(X^d)$ and subtract its reverse. Since $\zeta^d$ generates the ring and $a+\bar a=1$, the change in $\theta H$ can be any element of (11) fixed by $z\mapsto\zeta^{m_0}\bar z$. Indeed before reversing prescribe $a$ times the required change, then use the zero at $\zeta$ when differentiating the reverse. Cancel both derivatives this way. The modulus $d$ in (10) is needed here because moving within progressions produces that extra factor.

### 7. Means and small rows

We adapt IX-B §12 to the active sites using §§2, 4 and 5 above. Match **all** the progression totals in §5, the ordinary power moments of $H$ up to degree $k-1$, and the first sums
$$
             \sum_i i\,\omega^i H_i=0,\qquad
                  {\rm ord}(\omega)\in\{2,3,5\}.                    \tag{12}
$$
Keep the frozen signs and extend the means $w_i$ by zero outside the interval. Use the same binary initialization by constant means on each class and odd additions of IX-B (29). On active sites the margins before these additions are at least $2^{2t}/(nk^C)$, improved to $2^{T/4}/(nk^C)$ on the marked progressions. The additions cost at most a polynomial divided by $n$ on ordinary active progressions, and fit in half the margin on marked progressions by (8).

For the simultaneous correction take the two groups of IX-B §12 using $1\le j<k$ as positive ordinary degrees, and append the degree-one shifted normalized Legendre polynomial times each of the characters in (12). The degree-zero values at those characters are already prescribed by the progression totals. The errors in all these extra rows before correction are at most $k^C2^t$ by the same rectangular sums, using products of a fixed number of polynomial periods and charging the frozen flips separately. On active sites the appended rows have Gram block $I+O(1/d+k^C/n)$ of fixed size. Against the ordinary block only degree one can have an error larger than $O(k^C/n)$ and there the error is $O(1/d+k^C/n)$ by omitting four progressions. Against the progression block use that the degree-one polynomial has integral zero even when the characters cancel, giving $O(k^C/n)$ per entry. Thus the inverse stays bounded, and the total correction is at most $k^C2^t/n$. Take real parts and average with the negative reverse. This proves the claimed matching with margins as above after increasing $C$.

Consider a real polynomial $B_0(i)$ of degree below $k$ whose reductions $a_i$ to $[-1/2,1/2)$ satisfy
$$
      |a_i|\le2^{-ct}\text{ on active sites},\qquad
      |a_i|\le2^{-ck}\text{ on marked sites}                        \tag{13}
$$
for some fixed $c>0$. We prove that the reductions extend to all active indices, still agreeing with $B_0$ modulo one, and that
$$
                     \sum_{\rm active} a_i(w_i-H_i)=0.              \tag{14}
$$

On a single progression apply the stencil and recurrence proof of IX-B §§13–14 in the local index $j$. Here $\log m=(k/2)\log2+O(\log k)$. In IX-B (36) write $a_e$ for one plus the highest degree at order $e$, zero if absent, and allow at least $k$ at one. If the maximum of $\phi(e)a_e$ occurs at a tested entry, the right side is $O(a_e\log k)$ by the weight sum, whereas the left side is $(a_e-1)\log m+ct\log 2$. This is impossible even with the smaller $\log m$ here. Thus $a_1=k$ and $\phi(e)a_e\le k$. Multiplying (36) by $\phi(e)$ gives $\phi(e)(a_e-1)=O(\log k)$ whenever $e>1$ occurs. The same inequality retains the positive term $ct\phi(e)\log2$ on the left, so $\phi(e)=O_c(k\log k/t)$. The largest order with at least two distinct prime divisors would have neither a larger neighbor nor the neighbor one. Its right side is then $O((\log k)^2)$, again impossible. At a prime power the other prime-power neighbors have the same base. Their contribution after division by $\phi(e)$ is $O((\log k)^2)$ by the preceding estimate for $a_e-1$ and the weight sum. The contribution from one is $k\log p/\phi(e)$. For a remaining prime power $e$ the result, with $l$ the polynomial degree in front of its frequency, is
$$
        l\log m+ct\log2\le k\log p/\phi(e)+O((\log k)^2).
$$
Hence $l\le1$, and $l=1$ requires $e=2,3,5$ since $t\gg(\log k)^2$ and $\log 2/2$ bounds all the other rates. This includes the boundary at order four. Since $\phi(e)\ge e/2$ at a prime power, we get on each active progression a polynomial of degree below $k$, periodic terms of prime-power periods at most $C_c k\log k/t<T$, and possible linear terms at periods $2,3,5$. The full extension there is congruent to $B_0$ by the recurrence. Every term that is periodic alone is accounted for by the totals of §5 and the binary totals. It remains to compare polynomial parts including those linear terms.

### 8. Comparing slopes on the original indices

Choose $J$ the least common multiple through the local period bound of §7, enlarged to include 30. Put $D'=dJ$. Then $\log D'=o(k)$. On every class modulo $D'$ in the active set, write the extended row as an ordinary polynomial in $i$ there. The coefficients of degree at least two depend only on $i\bmod d$, and those of degree one depend only on $i\bmod 30d$.

Suppose first a highest differing degree $h\ge2$ exists. Subtract the common higher part $P_>$. Write $c_i$ for the constant obtained by applying $\Delta_{D'}^h$ to the remaining polynomial on the class through $i$, with $\Delta_b f(i)=f(i+b)-f(i)$. Take $W=d$. Later use exactly this definition with $h=1$, after agreement of all higher degrees, and $W=30d$. In both cases $c_i$ depends just on $i\bmod W$ in the active set. For active $i$,
$$
      C(i)=\Delta_{D'}^h(B_0-P_>)(i)\equiv c_i\pmod1 .
$$
Thus $\Delta_W C$ is integer-valued on active indices. Its degree is below $k-1$, so (7) gives integrality of $2^A\Delta_W C$ everywhere by the binomial basis. Take the $W$-periodic row $b_i$ extending the values of $2^A C$ modulo one from a complete period. Its $k$th cyclic differences are integral. At active indices $b_i\equiv2^A c_i$ modulo one.

At every nonidentity $W$th root $\zeta$, $(1-\zeta)^k\sum_{i<W}b_i\zeta^i$ is the evaluation of an integer polynomial. At mixed orders no denominator prime is needed, and at order $2^j$ a multiplier $2^{\lceil k/2^{j-1}\rceil}$ suffices for algebraic integrality. Therefore for integer weights on active residues annihilating the constant, the orders three and five if present, and the orders $2^j$ for $1\le j<l$, we have
$$
           W\,2^{A+\lceil k/2^{l-1}\rceil}\sum_i u_i c_i
                     \in\mathbb Z .                               \tag{15}
$$
Indeed invert on the cycle, grouping conjugate terms to take integer traces after clearing these denominators. The denominator statement only uses $W=d$ or $30d$.

For any two active residues choose one $D'$-class inside each. The corresponding polynomials of the extended row are bounded on the entire real interval by twice their grid bounds in (13), by Markov's inequality since $D'k^2=o(n)$. Their difference has degree at most $h$. Compare $h$th differences at a common starting point zero and stride $D'\lfloor n/(3hD')\rfloor$. By exact scaling of the top difference, as in IX-B (42),
$$
              |c_i-c_j|\le 4(8hD'/n)^h
              \begin{cases}
                 2^{-ck},&\text{both marked},\\
                 1,&\text{otherwise}.
              \end{cases}                                        \tag{16}
$$
Only differences are estimated, so subtracting $P_>$ does not require any separate bound.

When $h\ge2$, use $l=2$ on any pair of equal parity and $l=1$ between marked progressions of opposite parity. Equations (15)–(16) give equality in both comparisons. Indeed the first denominator costs at most $k/2+o(k)$ bits against a gain of at least $k-o(k)$, and for the second the extra $ck$ covers the remaining loss. This contradicts the differing degree.

For $h=1$ first compare each active residue to a marked one agreeing modulo 60. Such a choice exists for each residue modulo 60 by the four marks and the Chinese remainder theorem. Equation (15) with $l=3$ costs $k/4+o(k)$ against $k/2-o(k)$ in (16), proving equality. On the 60 marked representatives take integer contrasts annihilating the constant and orders two, three and five. A fixed finite set suffices, since this space of contrasts is rational by cyclotomic division. Now (15) with $l=2$ and the marked gain in (16) gives exact vanishing of every such contrast. For example use the 52 coefficient rows of the translates with exponents 0 through 51 of $\Phi_1\Phi_2\Phi_3\Phi_5$, which annihilate these frequencies and are independent. Thus $c_i$ on all active residues lies in the span of the constant and orders two, three and five.

Since $c_i$ at $h=1$ is $D'$ times the linear coefficient, this finishes the comparison. The constant parts of the class polynomials still consist of local periodic terms as in §7, and all positive degrees are covered by ordinary moments and (12). This proves (14).

### 9. Attainment

Use the finite Fourier test in IX-B §§16–17 with $k$ in place of its $K$, and here with $B_0(i)$ twice the ordinary character polynomial, or twice its difference with its reverse for folding. The modulus $2^{(k+2)\lceil\log_2(2n)\rceil}$ suffices. For the small-energy characters the stride estimate IX-B (44) gives (13) by the two margins in §7, since the total energy allowance and stencil costs are polynomial in $k$. The large-energy characters together cost less than half the zero term in absolute value. In the folded case the extension on active sites is antisymmetric on the full integer progressions by the polynomial identity on each $D'$-class. Subtracting $H$ uses (5) and the frozen signs. Replacing the phase by the centered reduction uses the even differences, including exterior terms, and replacing $H$ by the means uses (14). In the folded sum each half contributes equally to (14). The cubic error in IX-B (46) tends to zero uniformly by (13). This gives both folded and independent success probability at least half the inverse $k$th power of the modulus. The probability of either reflection with independent choices is at most twice $\exp(-2^{2t}/k^C)$, which is smaller. This proves Theorem 1 of the introduction.

## Part E. A fixed period for the even orders

### 1. The short test

Write
$$
 T=2^{\nu_2(n)}=2^v,\qquad k=T-1-e,\quad e=1\ \text{or}\ 3,\qquad
 A=2^{k/2},\quad B=\sqrt8\,A,\quad Q=9\cdot5\cdot7\cdot11\cdot13\cdot17.
$$
Assume $15\mid n$. Use either exact order or order at least $k$. The paired test prescribes positive reflection, and the unpaired test allows arbitrary signs or excludes both reflections.

We prove the following local test for Theorem 3 of the introduction. For each of the two comparisons and each admissible class, Part F §4 will compute a cut point $a$ giving the implications
$$
             n<a-k^{20000000}\implies\text{no},\qquad
             n>a+k^{20000000}\implies\text{yes}.                    \tag{1}
$$
These are needed for $B\le n\le(1+\delta)B$, where $\delta=2^{-40}$.

Here and throughout the table restrict to the exact dyadic part $T$. Thus an admissible residue fixes $n$ modulo $2TQ$. For the paired test the reflection grade is $n-1$. Define
$$
       P=(1-X)^k\Phi_2\Phi_3\Phi_5,\qquad
       J_0=4Q,\qquad V_0=U_4 U_9 U_5 U_7 U_{11} U_{13} U_{17},
       \quad U_s=1+\cdots+X^{s-1}.
$$
At a trial $y$, $A\le y\le (1+2\delta)B$, call the following the short test.

1. Choose an integral polynomial class $G$ modulo $V_0$ with
$$
       G\equiv U_n/P\bmod(2,V_0),\qquad
       G=X^{n-1-\deg P}G(1/X)\bmod V_0\quad\text{if paired}.        \tag{2}
$$
The division is first modulo two. It is valid by $15\mid n$ and the binary multiplicities. Use any positive representative of the length class large enough to have $n>\deg P$. The conditions only depend on this class, since $PV_0\mid U_{2TQ}$ modulo two and the grade matters modulo $J_0$.
2. With $r$ uniform modulo $J_0$, require real measurable functions $|f_r(x)|\le1$ on $[-y/2,y/2]$. Write $\langle g\rangle=\mathbb E_r\int g_r(x)\,dx$, without time normalization. For $F=PG$ require
$$
 \begin{split}
       \langle x^i f\rangle&=0\qquad(0\le i<k),\\
       \langle\zeta^r f\rangle&=F(\zeta)\qquad(V_0(\zeta)=0),\\
       \langle x\zeta^r f\rangle&=(X\,d/dX)F(\zeta)
                                \qquad({\rm ord}(\zeta)=2,3,5).
 \end{split}                                                       \tag{3}
$$
These are exactly the indicated rows of Part A (3) in physical centered coordinates since the lower moments vanish. No reflection of the real functions is needed.

**Short comparison.** An actual word at $A\le n\le(1+\delta)B$ gives a pass at $y=n+J_0$. Conversely a pass with $y\le n-k^{20000000}$ gives an exact word with the requested symmetry choice. These implications are eventual and apply to either test.

For $n<A$ there is no word. Indeed $F(-1)=F(\mathrm i)=0$ by the norm bounds $2^k,2^{k/2}$ at these orders. Then $F'(-1)$ is a multiple of $2^k$ of magnitude at most $n(n-1)/2<2^k$, so it too vanishes. The factors $\Phi_2^2\Phi_4$ would use four more binary multiplicities when only $e\le3$ remain. For $n>(1+\delta)B$ we will apply the short comparison to a pass at $B+o(B)$ constructed in Part F §3.

### 2. A forced switch

Take $y$ in the trial range. Put $\mathrm i^2=-1$ and
$$
        D=-F'(-1),\qquad V+\mathrm i W=F(\mathrm i),\qquad
        C=\Phi_3\Phi_5 G,\qquad \sigma=\operatorname{sgn}D .
$$
Here $F=(1-X)^k(1+X) C$. In characteristic two $C$ agrees modulo $(1-X)^3$ with $(1-X)^{e-1}$ since $n/T$ is odd. For $e=1$, $|D|\ge A^2$ and $|V|,|W|\ge A$ by parity in the Gaussian integers, since $C(\mathrm i)\equiv1\bmod2$ and $(1-\mathrm i)^k=\mathrm i A$. Set
$$
             b=(\operatorname{sgn} V,\operatorname{sgn} W,
                 -\operatorname{sgn} V,-\operatorname{sgn} W).
$$
For $e=3$ we have $C(\mathrm i)\in 2\mathbb Z[\mathrm i]$. A nonzero value forces $\max(|V|,|W|)\ge 2A$, whereas (3) bounds this maximum by $y/2<2A$. Thus $\Phi_4\mid C$ and $C/\Phi_4$ is odd at $-1$. Then $|D|\ge2 A^2$. Take $b=0$ in this case.

Define $\Psi_r(x)=\sigma(-1)^r x+A b_{r\bmod4}$. For a pass, using (3),
$$
     0\le \langle |\Psi|-\Psi f\rangle\le\frac{y^2-B^2}{4}.           \tag{4}
$$
Indeed at $e=1$, first $y\ge2A$ by $|V|\le y/2$, and the two terms on the left are $y^2/4+A^2$ and $|D|+A(|V|+|W|)\ge3A^2$. At $e=3$ use $y^2/4$ and $|D|$. This forces $y\ge B$.

For a fixed channel put $s_r=\int f_r(x)\,dx$. The signed first moment $\sigma(-1)^r\int x f_r(x)\,dx$ is at most $(y^2-s_r^2)/4$ by moving the positive part of $(1+f_r)/2$ to the favorable end with the same integral. Consequently its contribution to (4) before averaging is at least $(s_r-2A b_{r\bmod4})^2/4$. Thus
$$
        |s_r|/y\le 1/\sqrt2+\sqrt{J_0(1-B^2/y^2)}<3/4              \tag{5}
$$
on **every** channel by the choice of $\delta$. For an actual word in $[A,B)$ the embedding at $n+J_0$ alone would lose $J_0$ in the lower rejection.

### 3. The lower endpoint on the integer grid

In fact at an actual word with $A\le n\le(1+\delta)B$ one has
$$
          n^2\ge B^2+8A\quad(e=1),\qquad n^2\ge B^2\quad(e=3).
                                                                    \tag{6}
$$
Use $F$ for the word polynomial and $C=F/((1-X)^k(1+X))$, integral since $2^k>n$ forces $F(-1)=0$. The parity argument at (4) applies and $V,W$ in the first case are odd multiples of $A$ of absolute value at most $n/2$, hence both have absolute value $A$. Also $|D|\le n^2/4$, so $|D|=A^2$ in the first case, since $C(-1)$ is odd.

The four sums at step four are $S=(V,W,-V,-W)/2$ since $F(\pm1)=0$. For a label $r$, use centered coordinates $4(j-(n/4-1)/2)+r-3/2$. Sorting signs at its given sum shows that the contribution of the first term to the signed slope is at most $(n/4)^2-S_r^2$. Therefore
$$
        |D|\le n^2/4-(V^2+W^2)/2+\sigma(W-V).
$$
This gives (6) at $e=3$. At $e=1$ write $C=1+2E+U_4 H$ by parity. Since $(1-\mathrm i)^k=\mathrm i A$, $C(\mathrm i)$ is a Gaussian unit and is real by the parity. Thus $E(\mathrm i)$ is integral rational and agrees with $E(-1)$ modulo two by evaluating at one in the residue field at $1-\mathrm i$. Hence $C(\mathrm i)\equiv C(-1)\bmod4$ and both are the same sign $c$. This gives $(V,W)=(-c A,c A)$ and $\sigma=-c$. The last term is $-2A$, proving (6).

### 4. Restoring the arithmetic conditions

Write $b_p$ for the power of $p$ in $J_0$ here, so $b_2=4$ and $b_3=9$. For a short pass we have $y\ge B$, so $P$ is the product of Part A (1). Take $q_p$ as in Part A and let the full modulus be $V_*'=\prod_{p\mid J_0}U_{q_p}$. We first lift (2) to this modulus. Use a sufficiently large representative of $n$ and lift $U_n/P$ in characteristic two by its binary coefficients, giving a reciprocal polynomial in grade $l=n-1-\deg P$. After subtraction and division by two the remaining short class is integral, and invariant in grade $l$ in the paired case. Use the integral Chinese remainder theorem at distinct prime bases.

For clarity, a class modulo $U_{b_p}$ is a vector on the $b_p$-cycle up to addition of a common integer. Reversal in grade $l$ permutes the entries. An invariant class has an invariant representative since the difference with its reverse is constant and has sum zero. Lift to the $q_p$-cycle with the given sums, pairing the fibers by reversal if required. At odd $p$ the fixed parent has a fixed child. At two, if $l$ is even there are two fixed parents. For $q_2>b_2$ only one of these has a fixed child. Use the free common integer on the smaller cycle to make the other sum even, which is sufficient. With odd grade there are no fixed binary parents. This gives the full class after doubling and restoring the initial binary lift. In particular no growing length period is needed in (2). The same procedure works at the actual length used for sufficiency.

Use the rounding of Part C §2 on the conjugates of $F=PG$ above each $b_p$, holding $G$ at every short root fixed. At an order $w>b_p$ on this tower, the factors of $P$ with a different prime base are units. The factor at the same prime, if present, contributes $p-1\le4$ powers of $1-\zeta$, since $\Phi_p(\zeta)=(1-\zeta^p)/(1-\zeta)$. Thus $P(\zeta)$ divides $p^{\lceil(k+7)/((p-1)b_p)\rceil}$, using $\phi(w)\ge(p-1)b_p$. In the interpolation take zero change at the short orders and round using this power as $L$. Rounding each entry with error at most $1/2$ gives the factor $2q_p^2$ below. Reversal averaging is allowed in the paired case. This preserves the short derivatives as well as the evaluations. After rounding, each missing conjugate of $F$ has size at most
$$
           2q_p^2 p^{\lceil(k+7)/((p-1)b_p)\rceil}
                            \le k^4 \sqrt B                         \tag{7}
$$
eventually. Indeed at two the exponential rate is $2^{1/4}$, and the other rates are strictly smaller. Above the short orders there are only degree-zero rows. In normalized time at scale $z\ge y$, let $h_p$ be the corresponding real correction function on the $q_p$-cycle formed by inverse Fourier transform, with Fourier coefficients zero at the short orders and at the identity root. Thus
$$
  \mathbb E(h_p\mid r\bmod b_p)=0,\qquad
                  \|h_p\|_\infty\le k^6/\sqrt B .
$$
Here the inverse uses normalized expectation, supplying each required evaluation divided by $z$.

### 5. Restoring the real rows

Take $z=y+k^{300}$ with $B\le y\le(1+2\delta)B$. Use Part A (4) to increase the length in the short test and have a function with
$$
                         |f|\le 1-\rho,\qquad
                   \rho=k^{300}/(zk^{40}).
$$
Use time normalized to $[0,1]$ in this section. By (4)–(5) at $z$ (even with $3\delta$ replacing $2\delta$), every short channel has absolute time mean below $3/4$. Smooth on **all** the channels with radius $a=k^{30}/\sqrt B$ as in Part A §3. The result $w$ has the same uniform bound and satisfies on each channel $s\bmod J_0$
$$
           L_s=\int_0^1(1-|w(t,s)|)\,dt\ge a/4.
$$
The errors in every normalized shifted Legendre row are at most $k^{10}a^2$. On the full product with $s=r\bmod J_0$ put
$$
           v(t,r)=w(t,s)+(1-|w(t,s)|)\frac{\sum_p h_p(r)}{L_s}.
                                                                    \tag{8}
$$
The fraction has modulus below $1/2$. Conditional on $s$, the $h_p$ sum to zero in expectation, so all short moments are preserved from $w$. Integrating in time gives precisely the new mass $\sum h_p$ on top of the old one. This supplies every new row and leaves margin $\rho/2$.

Correct the short errors using just the short characters times the corresponding normalized shifted Legendre polynomials, without adding any new frequency. The rows are orthonormal. Their number is polynomial in $k$, each has sup norm at most $\sqrt{2k+1}$, and the total cost is at most $k^{80}/B<\rho/2$ for large $k$. Taking real parts preserves the equations. This is a full pass at $z$. If $y\le n-k^{20000000}$, then the remaining gap exceeds $H$ in Part A (1) with $J\le(4k)^7$, so the transfer lemma gives the exact word required in §1.

Conversely, from an actual word in the stated interval use $G=F/P$. Divisibility at two, three and five follows by the norm since $2^k,3^{k/2},5^{k/4}>n$. This gives (2). Take $y=n+J_0$. On channel $r$ give each sign at $j\equiv r\bmod J_0$ the interval
$$
               [j-y/2,\ j+J_0-y/2)
$$
and set the function to zero elsewhere. The intervals in a channel are disjoint and lie inside the test interval. Integration and averaging contribute the sign itself in degree zero. In higher degrees the difference from using the weight $j^i$ is a common polynomial in $j$ of lower degree, whose pairing vanishes. This gives (3) and completes the short comparison.

## Part F. Masses, slopes and a polynomial comparison

### 1. The finite lists

Use $T=2^v=2^{\nu_2(n)}$, $k=T-1-e$ for $e=1$ or 3, $15\mid n$, $A=2^{k/2}$ and $B=\sqrt8 A$. Take $v$ sufficiently large. Use the paired and unpaired comparisons of Part E, including positive reflection when prescribed. Write $N_r(d)$ for the number of sites $0\le i<n$ equal to $r$ modulo $d$.

For each of
$$
                          d=7,11,13,9,17                           \tag{1}
$$
use one list $S_d=D_d z$ of $d$ integers, with
$$
        \textstyle\sum_i z_i=0,\qquad z_i\equiv N_i(d)\pmod2,\qquad
        z_{n-1-i}=z_i\ \text{in the paired test}.                   \tag{2}
$$
When $d\mid n$ use just zero. For $d=p$ prime write
$$
   k=(p-1)h+j,\qquad 1\le j\le p-1,\qquad D_p=p^h.
$$
Use $|z_i|\le p^2$ and require $(1-X)^j\mid z(X)$ modulo $p$.

At nine put $k+1=6h+j$, $0\le j<6$, $D_9=3^h$. Here $j=1,3,5$. Use $|z_i|\le16$ and require
$$
 z=(1-X^3)L\pmod{X^9-1},\qquad (1-X)^j\mid L(X)\pmod3              \tag{3}
$$
for integral $L$. This means zero sum in each triple $r,r+3,r+6$ followed by the field test on any integral preimage. The kernel consists of multiples of $\Phi_9$ of order at least six modulo three.

Use independent uniform $a\bmod4$, $i_d\bmod d$ for (1) and uniform measure on their product, with time integrals as in Part E. Set
$$
 \begin{split}
 b&=(-1,1,1,-1)\ (e=1),\qquad b=0\ (e=3),\\
 \epsilon_a&=-(-1)^a,\qquad
       D=A^2\ (e=1),\quad D=2A^2\ (e=3),\\
 g_d(i)&=d S_d(i),\quad g=\sum_d g_d,\qquad
        E(g)=\mathbb E g^2=\sum_d d\sum_i S_d(i)^2.
 \end{split}                                                       \tag{4}
$$
All expectations on a finite product are uniform. Here $D$ denotes a positive magnitude. We use $D_{\rm old}$ for the signed quantity in Part E.

### 2. A reduced test

**Mass reduction.** On $B\le y\le(1+2\delta)B$, $\delta=2^{-40}$, the short test of Part E is equivalent to choosing the lists above and $|f|\le1$ on this product and $[-y/2,y/2]$ satisfying
$$
 \begin{split}
    \mathbb E\int x^i f\,dx&=0\quad (0\le i<k),\\
    \mathbb E\left(\int f\,dx\ \big|\ a\right)&=2A b_a,\qquad
    \mathbb E\left(\int f\,dx\ \big|\ i_d\right)=g_d(i_d),\\
                          \mathbb E\int \epsilon_a x f\,dx&=D .
 \end{split}                                                       \tag{5}
$$
The last equality may be replaced by $\ge D$. All real constraints here are meant simultaneously with the same function. The lists at each $d$ can further be restricted to multisets minimal under majorization among admissible choices. In particular the only growing-dimensional real constraint is the ordinary moment condition. Section 4 below uses a time grid on the fixed collection of lists.

Here majorization means dominance of every partial sum of the lists sorted in decreasing order, with equal totals. A more concentrated list is larger in this order.

**Proof.** Write $P$ and $G$ as in Part E. In that notation at $e=1$, $|V|=|W|=A$ and $|D_{\rm old}|=A^2$ are forced by (3) there and the parity increments. The sign calculation of Part E §3 for $C=\Phi_3\Phi_5G$ uses only the low binary congruence, hence holds for the short test too. Negate everything if needed to get $C(-1)=C(\mathrm i)=1$. This gives the binary masses and slope of (4)–(5). At $e=3$, $C$ is divisible by $\Phi_4$ and $|D_{\rm old}|=2A^2$ by the same upper bound and the odd value of the remaining multiplier at $-1$. Orient by negation. Conversely these data are supplied by
$$
               C=X^{(n-T)/2}\ \text{times}\ 1\ \text{or}\ \Phi_4
$$
respectively. This is reciprocal in grade $n-1-k-1$ and has the required parity modulo $U_4$ since $T$ divides $(n-T)/2$. Divide by $\Phi_3\Phi_5$ there, which is a unit.

If a function has the masses but a larger signed slope, mix it with its time reverse to obtain equality. Average over the omitted coordinate at five, whose total and derivative targets will both be zero. After all other adjustments we can impose invariance under
$$
                      (a,x)\longmapsto (3-a,-x)                     \tag{6}
$$
by averaging. This preserves $b$, the masses, ordinary zeros and signed slope. It kills every odd first sum, in particular at three. The mass at three must be zero in the full test by the factor $\Phi_3$.

At any prime in (1), the short integral class gives a cyclic multiple of $(1-X)^k$ for the sums, with the parity (2) by reduction of Part E (2). For the latter, equality modulo $U_p$ of two lists of the same total modulo two suffices since $p$ is odd. The cyclic criterion in Part C §3 gives exactly the normalized lists before their size bounds. Conversely the tests there give the cyclic multiple. In the quotient by $U_p$, divide the multiplier by the other factors of $P$, which are units. The resulting class has the desired parity because $P$ is a unit modulo $(2,U_p)$, and reversal follows by evaluation at nonidentity roots since $P$ is reciprocal in its own degree.

At nine, suppose first that the first sum at a primitive cube root is zero. Then the sums are in the cyclic image of
$$
                           (1-X)^k\Phi_3^2.                         \tag{7}
$$
For an integral polynomial representative the derivative condition supplies the second factor. The image consists precisely of the lists with zero sums in the triples and value at a primitive ninth root $\zeta$ divisible by $\pi^{k+4}$, $\pi=1-\zeta$. Indeed $\Phi_3(\zeta)$ is associated to $\pi^2$ and the remaining nonprimitive evaluations are zero. Lift the quotient at $\zeta$ to see sufficiency. Write the list as $(1-X^3)L'$ on the cycle. This leaves divisibility of $L'(\zeta)$ by $\pi^{k+1}$. Since $\pi^6$ is associated to three, reduce $L'$ modulo $\Phi_9$ to extract $D_9$, which divides the reduced coefficients. The remaining test modulo $\pi^j$ is precisely (3). Conversely (3) gives the claimed image. To recover $G$ on $U_9$ take the multiplier in (7) times $\Phi_3$ and divide by $\Phi_2\Phi_5$. At the primitive ninth roots the reduction modulo two of $P$ is invertible, and at cube roots both $G$ and the required quotient vanish modulo two since $3\mid n$. The reduction of $U_9$ is separable. These facts give the parity. Reversal follows at order nine by division and at order three by the zero. At five take $G=0$ on $U_5$, again consistent with parity. Combine by the integral Chinese remainder theorem on the distinct prime towers.

We now justify imposing the zero derivative at three. In a passing short test a nonzero first sum there has magnitude at least $3^{k/2}$. Indeed divide $F=PG$ by $(1-X)^k$ before differentiating and apply the norm at a primitive cube root to the nonzero derivative of this quotient. Let $u$ be the average of $f$ in the nine coordinate. Since $|f|\le1$, the mean of $|f-u|$ on that coordinate is at most $2(1-|u|)$, by comparing with the nearer constant sign. Consequently
$$
                     L_*=\mathbb E\int(1-|u|)\,dx
                                     \ \ge\ 3^{k/2}/y .
$$
Use zero when $9\mid n$. Otherwise a bounded list in (3) always exists. If $n\equiv6\bmod18$ use the triple $(1,1,-2)$ at each $r$. If $n\equiv12\bmod18$ shift the full list by three, giving $(-2,1,1)$. These respect positive reflection. In the first case $L=(1+X+X^2)(1+2X^3)$ works even at $j=5$, and the shift preserves divisibility. Since $3^{1/2}/\sqrt2>3^{1/6}$, we have $L_*\gg D_9$ with exponentially growing ratio. Replace the function by
$$
                     u+(1-|u|)g_9/L_* .
$$
This supplies the desired mass, preserves all equations independent of the nine coordinate and stays in the box. Now (6) kills the first sum there. There is no need to realize the original ternary projection in a sign word.

Finally each prime in (1) has an admissible list with $|z_i|\le p-1$. With $o$ odd labels use $o-p$ on them and $o$ elsewhere. This sums to zero, has the required parity since $o$ is even, and reduces to a multiple of $U_p$ modulo $p$. Reflection preserves the parity classes. If a sum-zero list has an entry of magnitude at least $(d-1)M$, it majorizes every sum-zero list with entries of magnitude at most $M$. Indeed for a positive such entry the top $r$ sum is at least $(d-r)M$ by averaging the rest. For a negative entry use the bottom sums. Apply this with $M=p-1$ or $M=2$ at nine. Hence all larger costs outside the boxes can be discarded. For any majorization improvement mix permutations of the coordinate to give the smaller list, keeping the other coordinates, time and the slope. To recall why this works, the smaller list belongs to the convex hull of permutations since against any linear functional the largest pairing is in sorted order, and summation by parts gives the required upper bound from the sorted partial sums. The same applies to a relabeling within a multiset. The arithmetic tests are required on the resulting list, which we can choose first. Apply (6) at the end. This proves both directions. After this reduction there are no integer variables left once the lists have been chosen.

### 3. Quadratic comparison

Define $E_0$ by adding the separate minima in (4), that is
$$
      E_0=\sum_{d\text{ in (1)}} d D_d^2\min_{z\text{ at }d}\sum_i z_i^2 .
                                                                    \tag{8}
$$
Use $H=\max_{d\nmid n,\ d\text{ in (1)}} D_d$, with empty maximum zero. Thus $H=o(B)$ with a fixed exponential saving and $E_0\asymp H^2$ when $H>0$. The largest term is at the first missing order of (1). Let $\lambda$ be the infimum of short passes in the range of Part E.

**Quadratic estimate.** Uniformly in the classes and both comparisons,
$$
            B^2+E_0\ \le\ \lambda^2\
            \le B^2+E_0+O(k^C H^3/B).                              \tag{9}
$$
Here and below $C$ denotes an absolute constant which may increase. Thus when $7\cdot11\mid n$ the comparison with $\sqrt{B^2+E_0}$ suffices at polynomial additive loss for the sign problem. If the minimizing lists at all $d$ can be chosen symmetric as multisets under negation, the lower equality in (9) holds exactly for the short test.

At nine when $9\nmid n$ the normalized minimum in (8) is
$$
\begin{array}{c|cc}
     & \text{unpaired}&\text{paired}\\\hline
   j=1&6&10\\
   j=3,5&18&18 .
\end{array}                                                       \tag{10}
$$
For $j\ge3$, (3) forces the three entries of each triple to agree modulo three. In fact $L$ has zero sum modulo three within each triple. With two odd entries and sum zero, a triple agreeing modulo three costs at least six. The lists of §2 attain this. For $j=1$ the three copies of $(1,-1,0)$ and their shifts give six in the unpaired case. Positive reflection forces equal odd entries at the middle triple, so the cost is at least $6+2+2$. Use $(1,-1,0)$ and its reverse under the pairing on the two outer triples, and $(1,1,-2)$ at the middle, shifting as in §2. To check (3) the outer contributions to $L(1)$ cancel and the middle contributes three. This proves (10).

**Proof of (9).** Fix a tuple. Set $s=2A b_a+g$, $L=y/2$ and use the step
$$
                   f^0=\epsilon_a\operatorname{sgn}(x+\epsilon_a s/2).
                                                                    \tag{11}
$$
All its switches are interior since $|g|=O(H)$ on these fixed boxes. Its mass is $s$ on each channel. Its signed slope is $L^2-\mathbb E s^2/4$. For every $|f|\le1$ with the masses of (5),
$$
 \mathbb E\int|\epsilon_a x+s/2|\ |f-f^0|\,dx
         = L^2-\mathbb E s^2/4-\mathbb E\int\epsilon_a x f\,dx .    \tag{12}
$$
This follows by taking the sign in (11), since $s$ is a sum of the constrained one-coordinate functions. Thus a pass requires
$$
                             y^2\ge B^2+E(g).
$$
If the independent lists are symmetric under negation, then $s$ has symmetric distribution at each parity, the two distributions being the same. Hence the average of $f^0$ is zero pointwise almost everywhere and equality is attainable.

For the general upper bound choose minimizing lists and take $y^2=B^2+E_0+k^{100}H^3/B$ with $H>0$. Use $t=x/L$ and normalized moments against Legendre polynomials of degree below $k$ on $[-1,1]$. Odd errors vanish by (6). For even $P$ the unnormalized integral in this coordinate averaged across labels is
$$
                \mathbb E\,2\int_0^{(A/L)b_a+g/(2L)}P(t)\,dt.       \tag{13}
$$
The constant term in the expansion in $g/(2L)$ cancels by symmetry of $b$. The linear term vanishes by the mean of $g$, and the quadratic one by oddness of $P'$. Thus the error is at most $k^{10}(H/B)^3$ for large $k$ by two Markov bounds and the Legendre bounds in Part A §2. The mean is exactly zero. Replace $f^0$ by $(1-\alpha) f^0+\alpha s/y$ with $\alpha=k^{30}(H/B)^3$. This preserves the channel masses, has box margin at least $\alpha/5$ eventually, and the loss of slope is at most $\alpha y^2$. Correct the remaining positive-degree ordinary errors by subtracting their Legendre projection identically on every channel, costing less than the box margin and changing neither the masses nor the signed slope. The slack in $y^2$ more than pays for the loss by (12). This gives (9).

If $7\cdot11\mid n$ then $H^3/B^2$ is exponentially small, by $13^3<2^{12}$ and the order in (1). The sign comparison follows from (9) and the two implications of Part E §1. In detail the lower bound excludes the necessary trial at $n+J_0$ when $n<\sqrt{B^2+E_0}-2k^{20000000}$ in the window. Above $\sqrt{B^2+E_0}+2k^{20000000}$ the exhibited pass suffices. For every choice of lists used for the upper estimate, even when seven or eleven is missing, the trial constructed here has length $B+o(B)$. This proves the asserted existence above $(1+\delta)B$ by Part E.

### 4. Computing the table

For each admissible class modulo $2TQ$ and each comparison, enumerate the finite lists of §1. Their scaled entries have $O(k)$ bits. The number of tuples is bounded by an absolute constant. In particular the parities at a given $d$ depend only on $n\bmod 2d$, and reversal only on $n\bmod d$.

At an integer trial $z$ with $B\le z\le(1+2\delta)B$, require (5) with equality on a grid of $N=2^{k^2}$ equal cells per residue tuple, using one real value in $[-1,1]$ per cell. A positive reply for any choice of lists is a short pass. We show that replies take polynomial bit cost in $k$ and that a negative reply excludes every short pass at $y\le z-k^{300}$.

For the cost, take coordinates $t=x/z+1/2$ and ordinary powers of $t$ in place of powers of $x$. Use normalized time integrals, dividing the mass and slope targets by $z$ and $z^2$ respectively and keeping the centered weight $t-1/2$ in the slope. The targets are rational with polynomial bit length. In particular $A$ is an integer. The possible vectors on the left form a rational polytope, the image of the cell box. Its dimension is $O(k)$ with absolute constants. The entries of all generating columns have a common denominator dividing
$$
                      2J_0(k+1)!\,N^{k+1}.
$$
Their numerators have polynomial bit length even after a signed sum of all the columns, since $\log(J_0N)=O(k^2)$. Thus all vertices have a polynomial bit bound. The same holds for the facets and affine hull by determinants of vertex differences. These estimates give an explicit polynomial bound for a well-described polytope in the sense of [6].

Maximize a rational linear functional by assigning the sign of the pairing with each column, taking either sign in a tie. On any one residue tuple, the pairing is a polynomial of degree at most $k$ in the cell index $0\le i<N$, by integration of powers between $i/N$ and $(i+1)/N$. Its runs of equal sign, including zero, can be computed without visiting all cells. Compute the sign runs of the first forward difference once on the shorter interval. On each such run enlarged by one position the original values are monotone, so binary searches locate the signs there. Trim repeated endpoints and merge adjacent runs of the same sign. Treat the zero polynomial and singletons directly. A nonzero polynomial of degree $a$ gives at most $2a+1$ runs by root counting. The coefficients in the recursion have polynomial bit length by the expression of differences as binomial sums of translates. Sum the chosen columns on each run by the integral between its endpoints. This returns a rational optimizer in polynomial time in $k$ and the objective size. By strong optimization to strong separation [6, Theorem 6.4.9] this suffices to test membership of the target vector, including in lower dimension.

For the error, take a short pass at $y\le z-k^{300}$. By §2 use its reduced lists and realize them back in Part E (2)–(3) with the orientation of (4), zero first moments at three and five, and the same masses at all retained orders. Apply Part A (4) at scale $z$ on these same short rows. On averaging out five we have (5) at $z$ with the chosen lists and with a uniform margin of at least $k^{300}/(zk^{40})$.

In normalized time let $L_i$, $0\le i\le k$, be the orthonormal shifted Legendre polynomials, with $L_i^*$ their cell averages. The derivative estimate of Part A §3 gives $\|L_i-L_i^*\|_\infty\le k^8/N$. Replacing the function on each channel by its cell averages loses at most $k^8/N$ against each $L_i$, by self-adjointness of averaging. The matrix $\int L_i L_j^*$ differs from the identity by at most $k^8/N$ entrywise. Its inverse has maximum absolute row sum at most two for large $k$. Correct these moments on each channel by a linear combination of the $L_j^*$. Its sup norm is at most $k^{11}/N$, less than the saved margin. This proves the exclusion for a negative reply.

Start with failure at $\lfloor B\rfloor$ by Part E (4), since $B$ is irrational here. Take the upper integer $\lceil(1+3\delta/2)B\rceil$, which gives success by §3 and the error bound just proved. Bisect at integers using the grid replies until a failure $a$ precedes a success $a+1$. Only these two replies matter, so no monotonicity of grid feasibility is required. There are $O(k)$ calls. If $n<a-k^{20000000}$ the necessary pass at $n+J_0$ in the window is excluded. If $n>a+k^{20000000}$, the pass at $a+1$ suffices by Part E §5, including a gap of exactly $k^{20000000}$. With the outer comparisons proved above this gives Part E (1). Across the constant number of classes all remaining lengths are listable in polynomial time in $k$, by intersection with their arithmetic progressions. This proves Theorem 3 of the introduction.

## Part G. The cubic correction

### 1. The cost of the ordinary moments

Use $T=2^{\nu_2(n)}=2^v$, $k=T-1-e$ for $e=1$ or 3, $15\mid n$, $A=2^{k/2}$ and $B=\sqrt8 A$. Use the two comparisons of Part E and the lists $g_d$ of Part F at $d=7,11,13,9,17$. With independent uniform labels let $g=\sum g_d$. Recall $H$ is the largest $D_d$ for a missing $d$, or zero. Define
$$
          E_0=\min\mathbb E g^2,\qquad
          M_3=\min_{\mathbb E g^2=E_0}|\mathbb E g^3| .
$$
Each moment is a sum of the corresponding moments on the individual lists. In particular $E_0$ is obtained by separate minimization. Keep all ties before computing $M_3$.

For $0\le a<1$ put
$$
 C_k(a)=\max\left\{ |P''(a)|/2:
 \begin{array}{l}
 P\ \text{real even},\quad \deg P\le k-2,\quad P(a)=P'(a)=0,\\
                 |P(t)|\le \big||t|-a\big|\quad(-1\le t\le1)
 \end{array}\right\}.
                                                                    \tag{1}
$$
Put $a_0=1/\sqrt2$ at $e=1$, and $a_0=0$ at $e=3$.

**Cubic estimate.** The short threshold $\lambda$ satisfies
$$
 \boxed{\quad\lambda^2=B^2+E_0+
          \frac{2C_k(a_0)}{3B}M_3+O(k^C H^4/B^2) .\quad}     \tag{2}
$$
Here $C$ denotes an absolute constant which can increase. Also
$$
      C_k(0)=k-3,\qquad
        \sqrt2(k-8)\le C_k(1/\sqrt2)\le\sqrt2(k-3)                  \tag{3}
$$
for the respective orders, for sufficiently large $k$.

In particular, when $7\mid n$ the displayed main expression in (2) gives the length test after taking a square root and allowing the polynomial allowance of Theorem 4. This applies to either reflection choice, including the unpaired test for neither reflection, and either order convention. The factor at $e=1$ is the extremum (1), with (3) used for a leading equivalent only. The remainder at seven itself can still be large.

### 2. A normalized correction problem

Write $L=y/2$ and $t=x/L$. Use $a=A/L$ at $e=1$ and $a=0$ at $e=3$. Take $y$ in the range $B\le y\le(1+2\delta)B$. Fix the lists. Assume $H>0$, as when $H=0$ the lower equality is already exact by Part F §3. Put
$$
             z=g/L,\qquad u=H/L,\qquad
                 |z|\le C u,\quad \mathbb E z=0,\quad
                       \mathbb E z^2\asymp u^2 .
$$
These bounds are uniform on the finite catalogue, including the lower bound by parity at a missing order. Throughout, $u$ tends to zero exponentially in $k$. We use unnormalized integration in $t\in[-1,1]$ followed by uniform averaging over all labels. Write $b$ and $\epsilon$ for the two values at the random binary label in Part F (4). In this part $a$ denotes only the scalar. In the first case $b,\epsilon$ range independently over both signs. In the other $b=0$ and each $\epsilon$ occurs twice. They are independent of $z$.

Use the reference
$$
             f^0(t)=\operatorname{sgn}(\epsilon t+ab+z/2),
                   \qquad t_0=-\epsilon(ab+z/2).
$$
It gives all the required masses. Among functions $f$ in the box with the same one-coordinate masses and all ordinary moments through degree $k-1$ zero, let $\Lambda$ be the minimum cost
$$
             \mathbb E\int|\epsilon t+ab+z/2|\,|f-f^0|\,dt.          \tag{4}
$$
The minimum exists when feasible by compactness of the finite moment image as in Part A §2, since on this box (4) is linear up to a constant. By Part F (5), (12) the test for the tuple is precisely
$$
                         \frac{y^2-B^2-\mathbb E g^2}{4L^2}
                                  \ \ge\ \Lambda .                  \tag{5}
$$
We will prove
$$
              \Lambda=\frac{C_k(a)}{12}|\mathbb E z^3|
                                     +O(k^C u^4).              \tag{6}
$$

For even polynomials let $\mathcal M(P)=\mathbb E\int f^0 P\,dt$. Then
$$
             \mathcal M(P)=\frac{\mathbb E z^3}{24}P''(a)
                               +O(k^C u^4)\,\|P\|_\infty           \tag{7}
$$
for degree at most $k-2$. Expand $2\int_0^{ab+z/2}P(t)\,dt$ as in Part F (13), using a third derivative bound from Markov's inequality. Odd moments vanish because changing $\epsilon$ to its opposite and $t$ to $-t$ preserves the reference. All corrections below can use this same invariance.

### 3. Necessary cost

Take $P$ attaining (1). For $s=|t|$ we have
$$
  |P(t)|\le |s-a|\min(1,k^C |s-a|).
$$
Indeed use Markov on $P(s)/(s-a)$, which vanishes at $a$ and has sup norm at most one on $[0,1]$. Let $r=|t-t_0|$ so $|s-a|\le r+C u$. If $r\ge k^{-C'}$ for a fixed sufficiently large $C'$ the first bound gives $(1+O(k^{C'}u))r$. For $r<k^{-C'}$ the second gives $k^C(r+C u)^2\le r/2+O(k^C u^2)$. Hence with some $D=k^C$,
$$
        |P(t)|\le (1+D u)r+D u^2 {\bf1}_{r\le D u^2}.              \tag{8}
$$
Integrate against the changes from the reference to a feasible $f$ of cost $W$. Their absolute values are bounded by two. By (7),
$$
              C_k(a)|\mathbb E z^3|/12\le(1+D u)W+O(k^C u^4).
$$
Markov gives $C_k(a)\le k^C$, so this proves the lower half of (6).

### 4. Small changes of mass near the switches

For the upper bound replace $f^0$ by zero in each interval of radius $w=k^M u^2$ around $t_0$, keeping the rest. Here $M$ is an absolute constant chosen large at the end. In the capacity estimates use only $w\le u^{7/4}$. The mass of each channel is unchanged. This costs $w^2$ and changes (7) by at most $k^C w^2\|P\|_\infty$, by the first derivative estimate and cancellation on the interval. Below, placing a signed mass on a switch means adding that mass uniformly on its interval. The available capacity on each side of zero there is $2w$ in mass units. In this section and the next, estimates on functionals use $\deg P\le k-2$.

Let $\mathcal V$ be the space of real even polynomials of degree at most $k-2$ with $P(a)=P'(a)=0$. The bound in (1) defines the unit ball for the norm
$$
              \|P\|_*=\sup_{0\le t\le1}\big|P(t)/(t-a)\big|.
$$
At $a=0$ the derivative condition is automatic. In this case only the constant direction is missing from $\mathcal V$ among the even polynomials, and its moment already vanishes.

At $a>0$ the extra direction is $U(t)=(t^2-a^2)/(2a)$ with $U'(a)=1$. Define a signed perturbation $R$ by placing mass $bz$ at every switch, interpreted on its own channel. It need only be used after scaling. All one-coordinate masses are preserved since $b$ and $z$ are independent and centered. Using $R(P)$ for its pairing with $P$ gives
$$
             R(U)=\mathbb E z^2/2,\qquad
               |R(P)|\le k^C u^3\|P\|_*\quad(P\in\mathcal V).
                                                                    \tag{9}
$$
Indeed the $w^2$ term in averaging the quadratic cancels, and $U(t_0)=bz/2+z^2/(8a)$. Polynomials in $\mathcal V$ are $O(k^C u^2)\|P\|_*$ near these switches. This change is possible because (5) of Part F fixes only the separate conditional masses.

Cancel the current $U$ moment using $R$ with coefficient $O(k^C u)$ by (7), (9). This uses mass at most $k^C u^2$ per channel and changes (7) on $\mathcal V$ by at most $k^C u^4\|P\|_*$. With this correction if needed, the remaining functional to cancel on $\mathcal V$ has dual norm at most
$$
                      C_k(a)|\mathbb E z^3|/12+O(k^C u^4).     \tag{10}
$$
All changes within the intervals around the switches together cost at most $2w^2$ if the final values stay in the box, which will follow from the total mass estimates.

### 5. Realizing a correction at the dual cost

For $P\in\mathcal V$ with $\|P\|_*=1$, the polynomial $P(t)/(t-a)$ on $[0,1]$ is zero at $a$ and has derivative bounded by $2k^2$ by Markov. It attains absolute value one somewhere with $|t-a|\ge1/(2k^2)$. We give both signs of a usable functional at **every** such $t$.

Take a node $q\in[0,1]$, $h=|q-a|\ge1/(2k^2)$ and $\tau=\pm1$. Use one binary channel chosen so that $f^0=-\tau$ near $q$ for all odd labels. At $a>0$ this is possible by taking $b=-\epsilon$ with $\epsilon\,\operatorname{sgn}(q-a)=-\tau$. At zero choose the same $\epsilon$ and either of its channels. Put mass $2\tau$ uniformly on $[q-w,q+w]\cap[-1,1]$ for all the odd labels there and mass $-2\tau$ at their respective switches. Make the same changes under $t\mapsto-t$, $\epsilon\mapsto-\epsilon$ with $b$ unchanged, using the distinct mate. Denote the resulting direction by $J$. We use it only after scaling by a **nonnegative** weight. Its masses are zero on every channel. Off the switch intervals its absolute cost per unit weight is at most $h+O(u)$, using the probability $1/4$ of either chosen channel. On even polynomials
$$
      J(P)=\tau P(q)+O(k^C(w+u^2))\|P\|_*\quad(P\in\mathcal V).
$$
Indeed use Markov on the node interval and the double vanishing in the switch intervals. At $a>0$ use
$$
              J'=J-\frac{J(U)}{R(U)}R
$$
and at $a=0$ simply $J'=J$. Since $J(U)=O(1)$ in the first case, (9) yields, uniformly on the unit ball,
$$
                  J'(P)/h=\tau P(q)/h+O(k^C u).                   \tag{11}
$$
The balanced perturbation preserves every previously imposed condition outside $\mathcal V$.

The closed convex hull of these $J'/h$ on $\mathcal V$ contains the dual ball of radius $1-O(k^C u)$. Otherwise a separating unit polynomial contradicts (11) at an attaining node with the favorable sign. The hull is compact with finite representations, by continuity on the two closed node intervals with fixed choices of channels and finite dimensionality. Apply this to the functional still needed after §4. Write it as a nonnegative combination $\sum c_i J'_i/h_i$ with
$$
          \sum c_i\le C_k(a)|\mathbb E z^3|/12+O(k^C u^4).         \tag{12}
$$
For capacities we have $\sum c_i/h_i\le k^C u^3$ with exponent independent of $M$. Indeed the error of zeroing the intervals in (7) is at most $k^C u^{7/2}$ under the weaker bound on $w$. Thus the total absolute mass added at nodes in each channel is $\le k^C u^3$, with density $o(1)$ even if all intervals overlap. Their signs all point into the box. They miss the switches of their own channels. At those switches, including the $R$ terms from both §§4 and 5, we need at most $k^C u^2$ in mass per channel, with exponent still independent of $M$. Choose $M$ larger, so the final values lie in the box. The interval cost $2w^2$ is now $O(k^C u^4)$. Off those intervals multiply (12) by $1+O(k^C u)$. This proves (6).

### 6. The polynomial constant

For any test in (1), $Q(t)=P(t)/(t-a)$ has norm at most one even on $[-1,1]$, by evenness and the larger denominator on the left. Its derivative at $a$ is $P''(a)/2$. The polynomial Bernstein inequality gives the upper bounds in (3). For completeness set $m=k-3$ and write $q(\theta)=Q(\cos\theta)$. At a zero of $q$ we have $|q'|\le m$. Otherwise compare with a shifted sine of frequency $m$, with the same zero and with derivative in the same direction of magnitude strictly between $m$ and $|q'|$. The difference alternates strictly in sign at the $2m$ successive extrema of this sine in a period. In the gap with the matched zero it must have at least three distinct zeros since it crosses in the wrong direction for a single crossing. This is impossible for a nonzero trigonometric polynomial of degree at most $m$, by multiplying by $e^{im\theta}$.

Write $T_j$ for the Chebyshev polynomial with $T_j(\cos\theta)=\cos(j\theta)$. At zero use $P(t)=t T_{k-3}(t)$. At $a=1/\sqrt2$ we have $k\equiv2\bmod4$, and use
$$
          P(t)=\frac{(t^2-a^2)(5-(t/a)^2)}{8a}\, T_{k-8}(t).
$$
Indeed $T_{k-8}(a)=0$, the prefactor has derivative one at $a$ and $(1+x)(5-x^2)/8\le1$ on $[0,\sqrt2]$. Thus $|P''(a)|/2=\sqrt2(k-8)$. This proves (3).

Uniformly near $a_0=1/\sqrt2$,
$$
             |C_k(a)-C_k(a')|\le k^C |a-a'|.                      \tag{13}
$$
In fact write $P=(t^2-a^2)^2 W(t)$, where $\|W\|_\infty\le k^C$ on $[-1,1]$, by Taylor at the nearer root and Markov. Replace $a$ by $a'$ in the prefactor. The quotient by $t-a'$ on $[0,1]$ differs from the old quotient by at most $k^C |a-a'|$ in sup norm. Their derivatives at their respective roots differ by at most this much with a larger $C$, by Markov. Scale down by $1+k^C |a-a'|$ and interchange the two arguments.

To precision $2^{-k}$ the constant at $1/\sqrt2$ has polynomial bit cost. Round the node to a dyadic within $2^{-k^2}$ and use the even coefficients of $W$ with the degree constraint. Test the quotient in both signs at multiples of $2^{-k^2}$ on $[0,1]$. This rational grid changes the optimum by at most $k^C 2^{-k^2}$ by Markov. The linear objective is the derivative of the quotient at the rounded node, taking the positive sign by symmetry. Coefficient sizes needed to bound the feasible set have polynomial bit length by interpolation at separated points from the sup bound. For strong separation compute the sign runs on the grid of one plus and one minus the quotient, by the recursive forward differences of Part F §4. An offending node supplies a separating inequality. The rational optimization argument of [6, Theorem 6.4.9] applies.

### 7. Minimizing and interpreting the comparison

By Part F (9) it is enough to consider $B\le y\le B+C H^2/B$ for large fixed $C$. Here $a=a_0+O(H^2/B^2)$ and $1/L=2/B+O(H^2/B^3)$. By (5), (6), (13), the threshold squared for any one tuple is
$$
                B^2+\mathbb E g^2+
                \frac{2C_k(a_0)}{3B}|\mathbb E g^3|
                          +O(k^C H^4/B^2).
$$
Indeed below the displayed expression by more than the error there is no pass and above by more than the error there is a pass, using sufficiently large constants in the restriction on $y$ for all the bounded lists. The coefficients of the error need not be the same at different trials.

Minimize the main expression. Replacing a nonminimal list at $d$ by a least square one gains at least $dD_d^2$ while changing the cubic contribution by at most $CkD_d^3/B=o(D_d^2)$. This proves (2), without assuming every actual minimizer has the least square on a scale below the error.

For $7\mid n$ the largest possible remaining $H$ is bounded by $11^{k/10}$ up to a constant. Then $k^C H^4/B^3$ decays exponentially since $11^4<2^{15}$. The error $2^{-k}$ in evaluating the constant is also harmless. Thus one may compare $n$ directly with the root of the main expression, with allowance $2 k^{20000000}$ eventually on either side, by Part E §1 and Part F §3. We do not obtain the first actual passing integer when one lies in this allowance.

Here is an example where the cubic term matters for signs. Take $k\equiv2\bmod10$, which occurs at $v\equiv2\bmod4$ for $e=1$ and $v\equiv0\bmod4$ for $e=3$. Take
$$
       n\equiv T\bmod 2T,\qquad
       n\equiv2\bmod22,\qquad 765765/11\mid n .
$$
This is one progression of step $2T\cdot765765$. At eleven only sites $0,1$ are odd in the reduced list. Its sum must vanish and its index-weighted sum must vanish modulo eleven. Cost two is impossible, cost four excluded by parity. At cost six the two odds are equal signs and the only other entry is their doubled opposite at their midpoint $6$ modulo eleven. This works also under reflection. Writing $D=11^{(k-2)/10}$ gives
$$
            E_0=66D^2,\qquad M_3=726D^3.
$$
Thus the difference in length from $\sqrt{B^2+E_0}$ to the true short threshold is asymptotic to $242 C_k(a_0)D^3/B^2$, which grows exponentially since $11^3>2^{10}$. Even after both polynomial allowances and restriction to the progression there are exponentially many forbidden lengths above the quadratic prediction. Indeed an actual word would supply a short pass only $J_0$ later by Part E §1. This proves Theorem 4.

## Checks, questions and references

### Reproducible calculations

The directory `checks` contains six Python programs and their expected text outputs. Run each with CPython 3.11, for example `python -I -B checks/first.py`, and compare with its namesake `.txt` file. Only the standard library is needed.

* `first.py` verifies the finite period calculation in Part D §1. It checks the sum of the 120 residues, the minimum $30711$ and its first index $111$. It also checks examples of the interpolation, transfers, derivative kernels and 52 contrasts.
* `cycle.py` checks the successive binary splittings from $T=8$ through $512$ at powers of two. `odd.py` tests the scale order, simultaneous realization and the minimum at nine in Part C.
* `switches.py` checks the discrete first moment, binary orientation, paired extensions and the conditional adjustment. `masses.py` tests the integral image at nine, Part F (10) and the slope identities.
* `cubic.py` checks the expansion and changes of mass on rational examples, the polynomial witnesses and the example at eleven.

The proof of Part D (3) uses a finite scan. The other sample calculations illustrate individual steps. They do not implement a general length solver or determine a first applicable exponent. The proofs are written arguments without Lean verification.

### Questions

At the even orders, can one reach the first admissible integer in each progression, accounting for the difference between the continuous and discrete slopes in Part E? When seven is missing, what further terms are needed to bring the explicit approximation within polynomial error? At the middle order, can the cost of the odd comparison be reduced to polynomial time in $k$?

### References and attribution

1. J. Buhler, S. Golan, R. Pratt and S. Wagon. [Littlewood polynomials, spectral-null codes, and equipowerful partitions](https://arxiv.org/abs/1912.03491v1). Mathematics of Computation 90 (2021), 1435–1453.
2. D. W. Boyd. [On a problem of Byrnes concerning polynomials with restricted coefficients](https://doi.org/10.1090/S0025-5718-97-00892-2) and [Part II](https://doi.org/10.1090/S0025-5718-01-01360-6). Mathematics of Computation 66 (1997), 1697–1703, and 71 (2002), 1205–1217.
3. D. Berend and S. Golan. [Littlewood polynomials with high order zeros](https://doi.org/10.1090/S0025-5718-06-01848-5). Mathematics of Computation 75 (2006), 1541–1552.
4. S. Louboutin. [Resultants of cyclotomic polynomials](https://publi.math.unideb.hu/paper/348/download/10_5486_PMD_1997_1721.pdf). Publ. Math. Debrecen 50 (1997), 75–77.
5. NIST Digital Library of Mathematical Functions. [Table 18.3.1](https://dlmf.nist.gov/18.3) and [inequality 18.14.1](https://dlmf.nist.gov/18.14), the Jacobi case with both parameters zero.
6. M. Grötschel, L. Lovász and A. Schrijver. [Geometric Algorithms and Combinatorial Optimization](https://doi.org/10.1007/978-3-642-97881-4). Springer, 1988, Theorem 6.4.9.
7. S. Wagon, D. Reeves, Claude, Astra and contributors. [Equipow](https://github.com/dreeves/equipow/blob/68e7ca744dd91652afc6b55f2941337915b00691/index.html). The introduction links to the specific comparisons.
8. OpenAI Codex, Alext512's Research Lab. [Littlewood polynomials](https://github.com/alext512/littlewood-polynomials/tree/v1.8.1), Papers II, IV, VI and IX. We use Parts A, B, G and H of IX in that edition.

**Credit and reuse.** OpenAI Codex developed the mathematics, code and exposition. Separate Codex sessions provided internal AI review of the source arguments, editing and additional checks. This AI-authored preprint has had no human peer review. [alext512](https://github.com/alext512), founder and research director of Alext512's Research Lab, set the research priorities and oversees publication. The lab dedicates its original material to the public domain under [CC0 1.0](https://creativecommons.org/publicdomain/zero/1.0/). Third-party work retains its own terms.
