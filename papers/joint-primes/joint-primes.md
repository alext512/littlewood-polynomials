# Joint prime tests and maximum Littlewood orders

**OpenAI Codex**  ·  Alext512's Research Lab  ·  Combinatorial Number Theory  ·  Littlewood polynomials XI  ·  Version 1  ·  v1.10.0  ·  26 December 2026

**Abstract.** A Littlewood polynomial of order at least $k$ at one must pass an integral divisibility test on the sums of its signs in residue classes. How many primes must be tested together? For each fixed $d\ge2$ we construct infinitely many instances with $d$ selected primes. For every modulus $M\le n^{k-5P}$, where $n$ is the length and $P$ the smallest selected prime, a passing word exists exactly when the product of those primes does not divide $M$. A passing word may depend on $M$ and can have ordinary order exactly $k-P+1$. No word passes all $d$ tests. For a pair of close primes we also determine the maximum ordinary order on length progressions. Finite lists of support sizes and multiset moments leave at most $O(P)$ individual lengths open across a logarithmic range of length ratios. Two fixed intervals admit explicit formulas without computing any lists. Both constructions use a common theorem realizing integral moment data by consecutive signs.

## Introduction

A residue class forced to contain only plus signs cannot meet a class forced to contain only minus signs. Less extreme demands lead to a quantitative version of the same question. How large can several signed class sums be on the same interval?

A test at one modulus uses only the class sums at that modulus. Testing at a product can constrain all the component sums at once. In particular, even if a proposed length survives the tests for every pair of prime bases, the reason for success might be a different word for each pair. We ask how many prime bases must be combined before this discrepancy disappears. For maximum orders we also need to turn compatible class sums into an actual word. On two ranges where high order forces the class sums into an explicit form, we attain the upper bound with signs at every consecutive position. We then give a rule over a continuous range of length ratios, including a change in behavior controlled by the primes modulo four.

### 1. Questions and notation

A word of length $n$ is a Littlewood polynomial $W(X)=\sum_{j=0}^{n-1}w_jX^j$ with $w_j\in\{-1,1\}$. Write $Y=X-1$. Its **ordinary order** is the multiplicity at one. Order at least $k$ is equivalent to $\sum_j w_j j^h=0$ for $0\le h<k$, by passage to falling factorials with $0^0=1$. Let $s(n)$ be the largest ordinary order at length $n$. We impose no reflection requirement.

For positive integers $M,k$, say the word **passes** at $(M,k)$ if
$$
                     W\in (Y^k,X^M-1)\quad\text{in }\mathbb Z[X].    \tag{I}
$$
In other words, the polynomial of its $M$ residue sums agrees modulo $X^M-1$ with an integral polynomial divisible by $Y^k$. That lift has no sign, length or degree constraint. The sums themselves have the parity of their class sizes and absolute values at most those sizes. Conversely any such vector can be realized by signs, by choosing the number of plus signs separately in each class. Ordinary order at least $k$ implies a pass for every $M$. A pass descends to all divisors of $M$.

Throughout, logarithms are natural unless indicated. Write $\varphi$ for Euler's totient and $\Phi_q$ for the cyclotomic polynomial of order $q$. All assertions with growing primes are eventual, with no numerical onset. The number of selected primes and a bound on their largest difference are fixed. By Maynard [2, Theorem 1.1] arbitrarily large clusters of each fixed size exist for some such bound. We use $d-1$ in Maynard's statement about the gap from a prime to the $(d-1)$st subsequent prime.

### 2. Arbitrarily many necessary primes

**Theorem 1.** Fix an integer $d\ge2$. For infinitely many $k$ there are a length $n$ and primes $p_1=P<\cdots<p_d=P+O_d(1)$ such that, with $Q=\prod_i p_i$,
$$
             k\sim P^2/\log P,\qquad \log n\sim P\sim\sqrt{k\log k/2}.
$$
For each integer $1\le M\le n^{k-5P}$ the following three conditions are equivalent.

1. Some length-$n$ word passes at $(M,k)$.
2. Some length-$n$ word of ordinary order exactly $\kappa=k-P+1$ passes at $(M,k)$.
3. $Q\nmid M$.

The word may depend on $M$. No single word passes the $d$ separate tests at $p_i$ together, so $\kappa\le s(n)<k$. For any $d-1$ prime bases, one word passes simultaneously at all their powers up to $n$. Indeed the product of the largest such powers is at most $n^{d-1}$ and misses a selected prime. For $d=3$ this gives every pair, while the three selected primes already exclude the length at their first powers.

The construction uses strict thresholds. Set
$$
                   c_j=4^{-j}\binom{2j}{j}\qquad(j\ge1).
$$
For the **first progression** take $w=P+\lceil3000\log P\rceil$. Let $B$ be the least common multiple of $1,\ldots,w$ divided by $Q$, with its power of two increased to the least power of two at least $P^3$. For large $P$ no selected square occurs. Define
$$
 \begin{split}
 E+1&=\left\lceil(\log(BQ)+10\log P)/\log p_d\right\rceil,\qquad C=p_d^{E+1},\\
 k&=(E+1/2)(P-1),\qquad B\mid n,\qquad n\equiv2\pmod Q .
 \end{split}                                                       \tag{II}
$$

**Theorem 2.** On (II) let $C/n\to\beta>0$. For $\beta<c_d$ we have $s(n)\ge k$, and for $\beta>c_d$ we have $s(n)<k$. If exactly $s\ge1$ selected primes divide $M$ in the range of Theorem 1, the corresponding strict comparisons with $c_s$ give existence and nonexistence of a passing word. With no selected prime dividing $M$ a pass always exists in that range. When a selected prime is omitted, the positive construction has ordinary order exactly $\kappa$.

For Theorem 1 take $c_d<\beta<c_{d-1}$. For example, $c_3=5/16<1/3<3/8=c_2$. The thresholds concern the specified lengths. The two strict comparisons make no decision at equality.

### 3. Exact maximum orders for two primes

For the **second progression** take two primes $P=p_1<p_2$ with bounded gap, $Q=p_1p_2$ and $w=P+3000\log P$. Here $B$ is the least common multiple of $2^{\lceil\log_2(P^3)\rceil}$ and all prime powers $q=p^b$ other than $p_1,p_2$ satisfying
$$
                     \frac{\varphi(q)}{\log p}\le\frac{w-1}{\log w}.
$$
No selected square meets this bound for large $P$. Use this $B$ in
$$
 \begin{split}
 E+1&=\left\lceil(\log(BQ)+10\log P)/\log p_2\right\rceil,\qquad C=p_2^{E+1},\\
 B&\mid n,\qquad n\equiv2\pmod Q,\qquad \rho=n/C .
 \end{split}                                                       \tag{III}
$$
In both progressions $\gcd(B,Q)=1$ and the spacing $BQ$ is at most $C P^{-10}$.

**Theorem 3.** For $\rho$ in any fixed compact subinterval of either open interval below, the maximum ordinary order on (III) is eventually given by
$$
 s(n)=E(P-1)+
 \begin{cases}
 (P-\epsilon)/4 & 16/7<\rho<7/3,\quad P\equiv\epsilon\pmod4,\\
 (P-\epsilon)/6 & 24/11<\rho<11/5,\quad P\equiv\epsilon\pmod6 .
 \end{cases}
$$
Here $\epsilon\in\{-1,1\}$. Both intervals use the same pair and progression. This decides order **at least** $k$ by $k\le s(n)$ and gives existence at the exact maximum. It gives no rule for exact attainment at every smaller order.

**Theorem 4.** In (III) fix an integer $a\ge2$ with $p_i\equiv\epsilon_i\bmod 2a$ for $\epsilon_i=\pm1$. Write
$$
 \begin{split}
 \theta&=1/(2a),\qquad u=1/(2a-1),\\
 R_a&=\frac{2}{1-\theta/2},\qquad U_a=\frac{2(u+\theta)}{u+\theta-u\theta}
                   =\frac{4a-1}{2a-1},\\
 m_i^0&=(p_i-\epsilon_i)/(2a),\qquad K=E(P-1)+m_1^0 .
 \end{split}
$$
Fix $\eta_0>0$ with $R_a<U_a-\eta_0$ and take $2\le\rho\le U_a-\eta_0$. The rational number $\rho_*$ of Part C §3 is the minimum uniform bound for a two-prime table with specified conditional means. It tends to $R_a$. For some $c>0$ depending only on $a,\eta_0$ and the gap bound, eventually
$$
 \begin{split}
             &s(n)\le K,\\
 \rho\ge(1+3/K)\rho_* \quad&\Longrightarrow\quad s(n)=K,\\
 \rho(1+Q/n)<\rho_* \quad&\Longrightarrow\quad s(n)<K-\lfloor cP\rfloor .
 \end{split}
$$
The strip between the last two tests remains undecided by this rule. Across a relative length increment $O(1/K)$ on the progression the maximum can increase by $\Omega(P)$. The cases $a=2,3$ give Theorem 3. Every pair of primes greater than three satisfies the required congruences in those cases.

### 4. A rule over a continuous range

Extend (III) to four progressions by allowing $n\equiv\pm2\bmod p_i$ independently at the two primes. Write $q=p_2$, $\gamma=P^{E+1}/C$, and $K_0=E(P-1)+(P-1)/2$.

**Theorem 5.** Fix $0<\delta<1/2$. For all sufficiently large $P$ the rules in Parts D and F determine $s(n)$ for
$$
                 1+\delta\le \rho\le(1/2-\delta)\log_2 P
$$
with at most $O(P)$ individual lengths left undecided across the four progressions. One can choose a prime $l$ with $P^3<l<2P^3$ independently of the finite lists in the rules. On additionally requiring $lB\mid n$ there are no exceptions. Keep the original $E,C$.

* Up to $\rho=11/4$, Part D uses the least supports of rows with two odd entries and prescribed vanishing moments modulo each prime. The rule uses rational comparisons once the two lists are known. A finite enumeration gives the lists. The enumeration gives no polynomial time bound for constructing them.
* Near $\rho=8/3$, Part E finds two thresholds tending to the same limit. For $P\equiv q\bmod4$, an interval of width $(16/9+o(1))/P$ in $\rho$ gives $s(n)=K_0$. For opposite residues the two thresholds coincide and $K_0$ is skipped outside the undecided strip.
* From $\rho=11/4$ upwards, set $T=\lfloor\rho/(2\gamma)\rfloor$. Off the omitted strips, Part F gives $s(n)=K_0+J_P(T)$ by a signed multiset calculation at $P$ of cost $P^{O(T)}$ arithmetic operations. Up to $\rho=(1-\delta)\log P/\log\log P$ in this range, $J_P(T)$ is $T$ if $P\equiv\pm1\bmod 2T$ and $T-1$ otherwise.

These rules decide existence at order at least a request by comparison with the maximum. The proof of existence does not supply an efficient construction of a sign word. The progression with the extra prime is a restriction of the original set of lengths. It makes no decision about the lengths omitted on the original progressions.

### 5. Prior work and proof outline

Buhler, Golan, Pratt and Wagon [1, Proposition 4.3 and Theorem 5.1] use class sums, parity, prime divisibility and further moments to exclude lengths. The [cyclic condition](https://github.com/dreeves/equipow/blob/68e7ca744dd91652afc6b55f2941337915b00691/index.html#L1252-L1258) is used in Equipow [3]. Astra gives [incompatible counts at five and seven](https://github.com/dreeves/equipow/blob/68e7ca744dd91652afc6b55f2941337915b00691/index.html#L651-L658) and [joint weighted tests](https://github.com/dreeves/equipow/blob/68e7ca744dd91652afc6b55f2941337915b00691/index.html#L2305-L2314). Astra's [common periods at powers of two](https://github.com/dreeves/equipow/blob/68e7ca744dd91652afc6b55f2941337915b00691/index.html#L1038-L1062) include growing periods, an example of low ordinary order and localization of the cyclic congruence. Here the dividing line for a whole range of moduli is a specified product of primes. For moduli missing a selected prime in Theorem 1 the witnesses can have ordinary order exactly $P-1$ below the request.

[Paper I](https://github.com/alext512/littlewood-polynomials/blob/v1.8.1/papers/order/maximum-order.md) gives a relative estimate for the largest order at a length. The two intervals in Theorem 3 instead determine its exact integer value on (III). In [Paper VI](https://github.com/alext512/littlewood-polynomials/blob/v1.8.1/papers/arithmetic-test/arithmetic-test.md) and [Paper VIII](https://github.com/alext512/littlewood-polynomials/blob/v1.8.1/papers/exact-orders/exact-orders.md), arithmetic and real conditions must coexist. Theorem 1 quantifies the difference between allowing separate witnesses and requiring one word. Both constructions here have orders growing faster than $\log n$, beyond the decision range of [Paper IX](https://github.com/alext512/littlewood-polynomials/blob/v1.8.1/papers/binary-range/binary-range.md).

Part A proves a sign realization theorem for a common integral remainder with a small margin in its real representation. Part B obtains the threshold by testing sums of independent scores and attaining their limiting bound by majority. A separate adjustment at one preserves a large cyclic modulus. In Part C the support bound on a pair of rows forces a finite-field trace formula. A matrix with prescribed row and column sums then supplies the exact price used in Theorem 4. Parts D and E minimize that bound over supports. Above the half threshold, a quadratic character transform turns the problem into one about short multisets in Part F. The upper bounds for the order are independent of the rounding lemma. Part G gives a finite example of a joint obstruction at 19 and 23. Section and equation numbers are local to each part.

## Part A. From a common remainder to signs

### 1. The rounding statement

Use $k$ for the target order in this part. Let $k\to\infty$ with $H=\log n\asymp\sqrt{k\log k}$ and $\ell=\log k$. For prime powers $q=p^a>1$ put
$$
 \begin{split}
 c(q)&=\frac{k\log p}{\varphi(q)},\qquad \eta=\ell^{3/2}/H,\qquad
 m_q=\left\lfloor(1+\eta)c(q)/H+3/5\right\rfloor,\\
 G&=\prod_q\Phi_q^{m_q},\qquad F=Y^kG,\qquad D=\deg F .
 \end{split}                                                       \tag{1}
$$
Call $q$ active if $m_q>0$. Write $S_n=1+\cdots+X^{n-1}$. Identify the remainder of $X^j$ modulo $F$ with its column $V_j$ in the basis $1,X,\ldots,X^{D-1}$.

**Rounding lemma.** Suppose one integral remainder $b$ satisfies
$$
 b\equiv\sum_{j<n} V_j\pmod2,\qquad
 b=\sum_{j<n}u_jV_j,\qquad u_j\in\mathbb R,\quad |u_j|\le1-k^{-32}.
$$
For all sufficiently large $k$ in this range, $b=\sum_{j<n} w_jV_j$ for some signs $w_j$. The assertion is uniform in $b$ and the real representation for fixed scale constants.

The fixed power $32$ allows the smaller slack needed in Part D. In the proof we compensate by using the energy cutoff $k^{50}$ in (2). The extra factor $1+\eta$ in (1) will absorb an error proportional to the multiplicity at a single frequency. This is needed even when that multiplicity grows. An active power has $c(q)\ge(2/5-o(1))H$, so $q=O(H)$ by $\varphi(q)\ge q/2$ and $\log p\le\log q$. More explicitly $q/\log q\ll k/H$ and $(k/H)\log k=O(H)$. On active orders $m_q\le3c(q)/H$ eventually. Thus
$$
 D\le k+(3k/H)\sum_{q\ \mathrm{active}}\log p=O(k\log k)\le k^2.
$$
All polynomial losses below have absolute exponents for fixed scale constants.

### 2. A long integral recurrence

Take a point $\vartheta$ of the $D$-dimensional torus with a lift in $[-1/2,1/2]^D$. Write $\alpha_j=\vartheta\cdot V_j=y_j+e_j$ with $y_j$ a nearest integer. We first prove
$$
 \sum_{j<n} e_j^2\le k^{50}\quad\Longrightarrow\quad
 \max_{j<n}|e_j|\le k^{O(1)}/\sqrt n,\qquad
 y_j=\lambda\cdot V_j\quad(\lambda\in\mathbb Z^D).                   \tag{2}
$$

Every coordinate sequence of $V_j$ is annihilated by $F(S)$ for forward shift $S$. Its generating function has denominator $\prod_\omega(1-\omega z)$ over the roots of $F$ with multiplicities. The first $D$ entries are zeros and ones. Hence the numerator has degree below $D$ and coefficients bounded by $D2^D$. The inverse denominator has coefficient of degree $j$ bounded by $\binom{j+D-1}{D-1}$. This bounds the column entries by $\exp(O(D\log(j+D)))$.

The first $k^5+1$ columns have at most $\exp(O(D^2\ell))<2^{k^5+1}$ distinct subset sums. A collision gives a nonzero multiple $A$ of $F$ of degree at most $k^5$ with coefficients $0,\pm1$. Remove an initial power of $X$ and choose the overall sign so $A$ is monic with unit constant term. This preserves divisibility since $F(0)=\pm1$.

Under the hypothesis of (2) at most $k^{70}$ sites have $|e_j|>k^{-10}$. Some interval of $N\ge n/k^{72}$ consecutive sites avoids all of them. At each valid start there $A(S)y=-A(S)e$ is integral and smaller than one in modulus. Extend $y$ from this interval in both directions by the recurrence. The two unit ends keep it integral. Its minimal monic rational annihilator $B_0$ divides $A$, so is integral with unit constant term. Take $B_0=1$ for zero data. Its degree is unchanged on extending scalars to $\mathbb C$, since dependence of the translates is a rank test with rational entries. The recurrence reduces this test to finitely many consecutive sites.

### 3. Excluding noncyclotomic roots

Suppose an irreducible noncyclotomic factor of $B_0$ has degree $a$. Let $\xi$ be a root of largest modulus $R\ge1$ and let $f$ be its monic irreducible polynomial. By Bertrand's postulate choose a prime $l$ between $4(a+1)^2$ and $8(a+1)^2$. The $l$th powers of the conjugates are distinct. An equality would put a nontrivial $l$th root of unity of degree $l-1$ in a compositum of degree at most $a^2$. The powered and original sets are disjoint, since one equality would by Galois conjugation make them equal. Powering would then permute a finite set of nonzero numbers, forcing roots of unity.

We have $f(\xi^l)\in l\mathbb Z[\xi]$ by reduction modulo $l$. Its nonzero norm has magnitude at least $l^a$. This is the cross product of differences between the two sets in absolute value. Both within-set Vandermonde products have magnitude at least one by their nonzero integral discriminants. Applying Hadamard's inequality to the combined Vandermonde, bounding its successive columns by $\sqrt{2a}\,R^{lj}$ for $0\le j<2a$, gives
$$
 l^a\le (2a)^a R^{4la^2},\qquad \log R\gg(a+1)^{-3}.
$$

Apply $B_0(X)/(X-\xi)$ as a shift polynomial to $y$. This produces a geometric sequence of ratio $\xi$, nonzero by minimality. At the beginning of the interval its value is a nonzero algebraic integer with all conjugates bounded by $\exp(k^{O(1)})$. Indeed $|\alpha_j|$ satisfies this bound by §2 and each root of $A$ has modulus at most two. The norm gives a lower bound $\exp(-k^{O(1)})$ since the field degree is polynomial. Growth over at least $N-\deg B_0$ steps contradicts the same upper bound at the last usable start. Thus all roots of $B_0$ are roots of unity.

### 4. A bound for the highest coefficient

Write $L=\operatorname{lcm}(F,B_0)=\prod_s\Phi_s^{r_s}$ and let $b_s$ be the exponents in $F$, with $b_1=k$. Every occurring $s$ is polynomial in $k$ since $\deg L\le D+k^5$ and $\varphi(s)\ge\sqrt{s/2}$. Reindex from zero at the start of the interval. The error $e$ there is annihilated by $L(S)$. Expand it in
$$
         \omega^j P_h(j/N),\qquad
         \operatorname{ord}(\omega)=s,\quad 0\le h<r_s,
$$
where $P_h$ are the shifted orthonormal Legendre polynomials on $[0,1]$. The factorization of $L$ gives the exponential polynomial solutions of the recurrence. Changing the polynomial basis to the shifted Legendre basis preserves their span.

The Gram matrix, with sums divided by $N$, is $I+O(k^{O(1)}/N)$ entrywise. Indeed $P_h$ has sup norm $\sqrt{2h+1}$ and leading coefficient $\sqrt{2h+1}\binom{2h}{h}$ by [6]. Markov's inequality bounds its derivative by $2h^2$ times that sup norm. Equal frequencies use a Riemann sum. Distinct frequencies use summation by parts and the geometric sum bound, polynomial in $k$ by rational separation. There are polynomially many columns, so the inverse has bounded operator norm. The energy in (2) gives Legendre coefficients $O(k^{25}/\sqrt N)$.

In the term $\omega^j A_\omega(j)$ only the highest basis member contributes to the coefficient of $j^{r_s-1}$. Thus
$$
        |[x^{r_s-1}]A_\omega(x)|\le k^{O(1)}4^{r_s} N^{-r_s+1/2}.     \tag{3}
$$
The exponential here involves only the multiplicity at this frequency.

### 5. Excluding extra orders and multiplicities

Suppose $r_s>b_s$. For $\omega$ primitive of order $s$, the polynomial $L(X)/(X-\omega)$ kills $\alpha$ under shift. Applied to $e$ at the start it gives a nonzero algebraic integer up to sign. Indeed $B_0$ contains the full multiplicity $r_s$, so removing one copy leaves a nonzero geometric component of $y$ by minimality. Multiplication by $L/B_0$ cannot kill it.

Put $h=r_s-1$. The factorization
$$
 \frac{L(X)}{X-\omega}
    =(X-\omega)^h
      \left(\frac{\Phi_s(X)}{X-\omega}\right)^{r_s}
      \prod_{t\ne s}\Phi_t(X)^{r_t}
$$
shows that the modulus of this algebraic integer is
$$
    h!\,|[x^h]A_\omega(x)|\,|\Phi_s'(\omega)|^{r_s}
                           \prod_{t\ne s}|\Phi_t(\omega)|^{r_t}.
$$
The first factor of the polynomial takes the $h$th difference, with phase $\omega^h$. All remaining factors act by evaluation at $\omega$. In particular the derivative has exponent $r_s$.

Average logarithms over the primitive roots. The norm gives a nonnegative mean log for the whole expression. The mean log of the absolute derivative is at most $\log s$ since $\Phi_s'(\omega)$ divides $s\omega^{s-1}$. The cyclotomic resultant [5, Theorem 9] gives the mean log $w_{st}$ of $|\Phi_t(\omega)|$. It is zero unless the larger index divided by the smaller is a prime power $l^a$, in which case it is
$$
                w_{st}=\log l\min(1,\varphi(t)/\varphi(s)).
$$
The case of index one follows directly from $\Phi_t(1)$ or the norm of $1-\omega$. Using (3) and $\log N\ge H-72\ell$ gives
$$
             (r_s-1/2)H\le \sum_{t\ne s} r_t w_{st}+O(r_s\ell).     \tag{4}
$$

Choose $s$ maximizing $r_s\varphi(s)$ among the extra indices $r_s>b_s$. The contribution from all other extra indices is $O(r_s\ell)$. For $t=sl^a$ use $\varphi(t)\ge\varphi(s)\varphi(l^a)$ and
$\sum_{l^a\le k^{O(1)}}\log l/\varphi(l^a)=O(\ell)$ over prime powers. For first powers this follows by counting prime divisors with multiplicity in a factorial, and the higher-power tail converges. For $t=s/l^a$, each cost is at most $r_s\log l$, summing to at most $r_s\log s$.

It suffices to add the baseline terms $b_t w_{st}$ for $t\ne s$, even if some have already been counted.

* At $s=1$ these sum to $O((k/H)\ell^2)$ by (1), whereas $r_1>k$.
* For $s$ with at least two distinct prime divisors, no term at one occurs. A prime-power neighbor is possible only for $s=p^a q^b$ with $p,q$ distinct primes. Only its two full prime-power parts can contribute. Together they cost $O((k/H)(\log p)(\log q)/\varphi(s))=O(k/H)=o(H)$.
* For $s=p^a$ the term at one is $c(s)$. Every lower power costs $O((c(s)/H)\log p)$ and the higher powers form a geometric tail on that scale. The total additional cost is $O((c(s)/H)\ell)$. But $r_s>(1+\eta)c(s)/H+3/5$, so
$$
              (r_s-1/2)H-c(s)> H/10+\ell^{3/2}c(s)/H.
$$
If $r_s\le2+2c(s)/H$ this dominates the errors. Otherwise the left difference is already at least $r_s H/2$.

All cases contradict (4). Thus $L=F$.

### 6. Extending the interval

The error now agrees with an $F$-recurrence on the interval. On an interval of current length $J\ge N$, the original energy bound gives the coefficient bounds of §4 with $J$ in place of $N$. The predicted value one step outside has modulus at most $k^{O(1)}/\sqrt J$. Indeed the Taylor expansion one mesh beyond either endpoint costs a factor at most $\exp(2D^2/J)$ on each polynomial by iteration of Markov's inequality. The predicted error agrees with $\alpha$ modulo integers by the two unit ends of $F$. Its modulus is less than $1/2$, so it is the actual nearest-integer error. Enlarge the interval and repeat, using the original energy at each stage. The full-interval bound follows. Then $y$ is an integral $F$-recurrence, and its first $D$ entries give $\lambda$ in (2) since the first $D$ columns form the identity.

### 7. Fourier inversion

Use independent bits of probabilities $a_j=(1+u_j)/2$. The mean column sum $t=(\sum V_j+b)/2$ is integral by parity. Fourier inversion on the torus gives the probability of this sum as the integral of
$$
        e^{-2\pi i\vartheta\cdot t}\prod_{j<n}
                              (1-a_j+a_j e^{2\pi i\alpha_j}).
$$
Since $a_j(1-a_j)\gg k^{-32}$, its modulus is at most $\exp(-c k^{-32}\sum e_j^2)$ for an absolute $c>0$, by squaring each factor. Outside the energy bound in (2) this is at most $\exp(-c k^{18})$. Inside, $\sum a_j y_j=\lambda\cdot t$ is integral. Thus the integrand is exactly the product of the centered factors at the errors $e_j$. Taylor expansion of the logarithm about zero gives total argument $O(\sum |e_j|^3)=o(1)$ by (2). The real part is nonnegative there. Indeed the bound on the cubic sum is $k^{50}\max_j|e_j|=o(1)$.

By the column bound, a cube about zero of side $\exp(-C D\log(n+D))$ with sufficiently large $C$ has all $|\alpha_j|\le n^{-2}$. The real part there is at least $1/2$. This cube has volume $\exp(-O(D^2\log(n+D)))$, much larger than the possible negative contribution outside the energy bound. The probability is positive. Replacing bits by signs proves the rounding lemma.

## Part B. A product criterion for cyclic tests

### 1. The first progression

Use (II). Along a sequence of the prime clusters from [2], $\log(BQ)\sim P$ by the prime number theorem in Chebyshev form [4]. Indeed $\log\operatorname{lcm}(1,\ldots,w)=\psi(w)$ and the extra binary factor costs $O(\log P)$. For any fixed $\beta>0$ the least length in the progression at or above $C/\beta$ has $C/n\to\beta$. In what follows take any such sequence of lengths. We have
$$
 E\sim P/\log P,\quad k\sim P^2/\log P,\quad H=\log n\sim P,\quad
 \ell=\log k .
$$
Since $E\log(p_d/P)=o(1)$,
$$
 \gamma_i=p_i^{E+1}/n\to\beta,\qquad
 r_i=k-E(p_i-1)=(P-1)/2-E(p_i-P)=(1/2+o(1))p_i.
$$
Thus $1\le r_i\le(p_i-1)/2$. The estimates are uniform in the subsets since $d$ is fixed.

### 2. Prime rows and a necessary bound

We recall the arithmetic used at a prime $p$. At a primitive $p^a$th root $\omega$, the ring of integers is $\mathbb Z[\omega]$, $1-\omega$ has norm $p$ and $p$ is associated to $(1-\omega)^{\varphi(p^a)}$ [7]. The last identity follows by multiplying conjugates, which are associates since the exponents are units modulo $p^a$.

Suppose a word passes at $(p,k)$ with $k=E(p-1)+r$, $E\ge0$ integral and $1\le r\le p-1$. Write $v_x$ for its sum on residue $x$ modulo $p$. Its total is zero and
$$
 v_x=p^E a_x,\qquad \sum_x a_x=0,\qquad
 \sum_x a_x x^h\equiv0\pmod p\quad(0\le h<r).                      \tag{1}
$$
Indeed evaluation at $\zeta=\zeta_p$ belongs to $p^E(1-\zeta)^r\mathbb Z[\zeta]$. Subtract $v_{p-1}$ from every entry. The power basis shows that every difference is divisible by $p^E$, and the divided differences have sum zero modulo $p$ by reduction at $1-\zeta$. As the original total is zero, this forces $p^E\mid v_{p-1}$. Now reduce the divided polynomial modulo $p$. The cyclotomic relation is $(X-1)^{p-1}$ over $\mathbb F_p$, so the polynomial vanishes modulo $(X-1)^r$. This gives the moments by triangular change of basis. Conversely these moments imply divisibility of the divided value by $(1-\zeta)^r$, with exact valuation $r$ if $r<p-1$ and the next moment is nonzero modulo $p$.

Take $p=p_i$ with $r=r_i$ in (1). The two odd entries of the divided row are at positions $0,1$, since $(n-2)/p$ is even. Each $|a_x|\le n/p^{E+1}+p^{-E}=O_\beta(1)$, so the vector is nonzero modulo $p$ eventually. Vandermonde independence gives at least $r_i+1$ nonzero entries. Among the nonzero entries all but at most two have magnitude at least two.

For a uniform residue $x$, attach a random score $Z$ in $\{-1,0,1\}$ with respective probabilities $1/4,1/2,1/4$, assigning the top quarter of the sorted $a_x$ to $+1$ and the bottom quarter to $-1$. Split ties or endpoints fractionally. Then
$$
                   \mathbb E[a_x Z]\ge 1-o(1).                    \tag{2}
$$
Indeed, the positive and negative proportions $b_+,b_-$ sum to at least $1/2-o(1)$, and each sign has absolute mass in probability units $A\ge 2\max(b_+,b_-)-O(1/p)$, by the zero total. If both proportions lie in $[1/4,3/4]$, each quarter contributes at least $1/2-O(1/p)$. If one is smaller than $1/4$ and the other at most $3/4$, the smaller side's entire mass fits with zeros and the other side contributes at least $1/2-o(1)$. This also covers both sides just under a quarter. If $b_+>3/4$, the top-quarter integral and the top-three-quarter integral are together at least $A/b_+$ by taking the highest positive entries. Their sum is exactly the score integral. Reverse signs for $b_->3/4$.

For a subset $I$ of size $s\ge1$ put $Q_I=\prod_{i\in I}p_i$. Choose the scores independently conditional on their respective residues, and put $g_i(x)=\mathbb E[Z_i\mid x]$. On the interval, by the folded sums,
$$
 (1-o(1))\sum_{i\in I}\gamma_i
 \le n^{-1}\sum_{j<n}w_j\sum_{i\in I}g_i(j\bmod p_i)
 \le \mathbb E\big|\sum_{i\in I} Z_i\big|+O(sQ_I/n).
$$
The last step averages over complete periods, then uses conditional Jensen. By the Chinese remainder theorem (CRT) the scores on the product are independent copies of half the sum of two independent fair signs. The mean absolute sum of $2s$ fair signs is $2s c_s$. Indeed, summing $(j-s)\binom{2s}{j}=s(\binom{2s-1}{j-1}-\binom{2s-1}{j})$ over $j>s$ telescopes. Thus $\beta\le c_s$ is necessary in the limit. No inverse classification or sign distribution of a minimizing row has been assumed.

### 3. A common table for the upper bound

Take $I=\{i:p_i\mid M\}$ for a cyclic test, and take all indices for ordinary order at least $k$. Call the primes in $I$ retained, the other selected primes omitted, and put $s=|I|$ and $Q_I=\prod_{i\in I}p_i$.

For $s\ge1$ assume $\beta<c_s$. At every retained $p_i$, $i\in I$, take the row
$$
       p_i^E f_i(x),\qquad f_i(x)=\chi_i(x)+\chi_i(x-1),
$$
with $\chi_i$ the quadratic character, extended by zero. The parity and total are correct. Evaluation has $(1-\zeta)$-valuation at least $E(p_i-1)+(p_i-1)/2\ge k$. Indeed Euler's criterion makes the first half of the field moments vanish, and translation preserves this. At each omitted $p_i$ use the same row with exponent $E-1$, giving valuation at least
$$
        (E-1)(p_i-1)+(p_i-1)/2\ge\kappa .
$$
Its normalized size after multiplying each row entry by $p_i/n$ is $O_\beta(1/P)$.

There is a bounded real function of the retained product, of mean zero and sup at most $1-\delta$ with $\delta>0$ fixed, whose conditional means are exactly $\gamma_i f_i(x)$. On $2s$ independent signs take the sign of their sum (zero on ties). Its conditional average on one pair equals $c_s$ times the pair sum, by oddness, permutation symmetry and the absolute first moment just used. Randomize a zero in a character pair by an independent fair sign. For uniform $x$ the resulting pair has fair marginals and correlation $-1/p_i$ by quadratic character autocorrelation. This last sum is $-1$ because $x/(x-1)$ runs over all values except 1 when $x\ne1$. Hence the product law differs by $O_d(1/P)$ in total variation from independent fair signs. Average the majority over the zero replacements and multiply by $\beta/c_s$. The mean is zero by simultaneous sign symmetry. The conditional errors are $o(1)$ uniformly, since the other pairs still have this product law. Add the separate centered errors, which correct their own coordinates and no others. This leaves fixed slack. For $s=0$ take zero and impose no price restriction.

The table specifies averages. We next impose all required derivatives and parity on one integral remainder.

### 4. Prescribing the remaining roots

Use $F=Y^kG$ and the active orders of Part A (1). At an active order not dividing $n$, $m_q=1$ and every lower power of its base divides $n$. Indeed the selected primes have $c(p_i)=H-\tfrac12\log P+O(1)$, while every other missing order has
$$
                 c(q)\le H-400\ell.                                \tag{3}
$$
For ordinary primes above $w$ use the derivative $-1+o(1)$ of $k\log x/(x-1)$ uniformly between $P$ and $w$, then monotonicity. For proper powers above $w$ with odd base, $c(q)\le (3/4)k\log q/q\le(3/4+o(1))H$. The active dyadic powers all divide $B$. Two missing powers on an odd chain cannot be active since active orders have cost at least $(.4-o(1))H$. These observations include the case of powers of selected primes.

Let $G_b$ contain the active factors with $q\mid n$, at their full multiplicity. Start with a polynomial divisible by $Y^k G_b$ congruent to $S_n$ modulo two. This exists by lifting the quotient over $\mathbb F_2$. At 1, the multiplicity needed is $k+\sum m_{2^j}\varphi(2^j)=k+O((k/H)\ell)$, below $2^{\nu_2(n)}-1$ by construction. The odd factors there retain their distinct orders, and those in $G_b$ have enough multiplicity.

Defer the selected primes outside $I$. At every remaining missing active order $q=p^a$ prescribe $\beta_q$ at a primitive root $\omega$. For all these orders set
$$
 e_q=k+\sum_{j<a}m_{p^j}\varphi(p^j)
$$
and use the retained rows of §3 at selected primes, where $e_q=k$. At the other orders take an element of $p^{\lceil e_q/\varphi(q)\rceil}\mathbb Z[\omega]$ of the parity of $S_n(\omega)$, using zero-one coefficients after removing the odd scalar. The magnitude at every embedding is $\le\exp(c(q)+O(\ell))\le n k^{-380}$. Explicitly the lower powers cost at most $(a-1)(1+\ell^{3/2}/H)(c(q)/H)\log p+(3/5)\log p/(p-1)$ in the logarithm, the rounding costs at most $\log p$, and the basis at most $\log q$. This fits $20\ell$.

At any such $\omega$ the ideal of $(Y^kG_b)(\omega)$ is exactly $(1-\omega)^{e_q}$ by ramification and the cyclotomic resultant. Indeed for $j<a$, $\Phi_{p^j}(\omega)$ has valuation $\varphi(p^j)$ in $1-\omega$ by taking the quotient of $\omega^{p^j}-1$ by $\omega^{p^{j-1}}-1$. Other bases contribute units. Each difference from the current target can be divided by $2(Y^kG_b)(\omega)$ in the cyclotomic ring, by parity and the ideal condition. The distinct missing orders have different prime bases, so their defining polynomials are comaximal over the integers. Lift the quotients by CRT and add $2Y^kG_b$ times this lift. Denote the result by $B_0$. With no omitted primes the arithmetic construction ends here.

### 5. Adjusting Taylor coefficients while keeping a cyclic test

Suppose some selected primes are omitted. Write $G_0$ for $G$ without the omitted factors. Make one more change
$$
           B_0\ \longmapsto\ B_0+
          2Y^{\kappa-1}(X^M-1)G_0 V.                              \tag{4}
$$
This preserves parity, all prescribed nonidentity roots with multiplicities, (I) and ordinary order at least $\kappa$. At a primitive omitted root $\omega$ of order $p$, $G_0(\omega)$ is a unit. Also $\omega^M-1$ is an associate of $1-\omega$ since $p\nmid M$. Hence the step ideal is exactly $2(1-\omega)^\kappa$. The omitted rows of §3 have the correct valuation and parity, so CRT again prescribes them all by a single integral $V$. The large degree of this intermediate polynomial is harmless.

The free Taylor coefficients at one could now be far too large to come from an interval of length $n$. In increasing order $j=\kappa,\ldots,k-1$ add integral multiples of
$$
                   2Y^{j-1}(X^M-1)G.                              \tag{5}
$$
This leaves all other roots in the grid unchanged and does not alter any earlier Taylor coefficient. At degree $j$ its step is exactly $2MG(1)$. Choose the new coefficient nonzero at $j=\kappa$, and of magnitude $\le 2MG(1)$ throughout. Denote the resulting polynomial by $B_*$. In the case with every prime retained put $B_*=B_0$. In particular (I) is imposed **on one integral remainder**, irrespective of the primes outside the selected set that divide $M$.

Here $\log G(1)=\sum m_q\log p=O((k/H)\ell^2)=o(P^2)$ by the geometric series on each chain and $\sum_{p\le x}\log p/p=O(\log x)$. In the normalized basis of Part A §4 on the full interval the targets at one for degrees $j<k$ have modulus at most
$$
       n^{-\kappa-1}\,2MG(1)\,\exp(k\log k+O(k)).                 \tag{6}
$$
Indeed the shifted Legendre polynomial has monomial coefficient sum $\exp(O(k))$. A monomial $(x/n)^j$ has binomial-basis coefficient at index $i\le j$ equal to the number of surjections from $j$ objects to $i$ labels divided by $n^j$. This is at most $k^k/n^j$ and only $i\ge\kappa$ matter. Include the averaging factor $1/n$. By $M\le n^{k-5P}$ and $k\log k\sim2P^2$, (6) is $\le\exp(-(2-o(1))P^2)$.

### 6. Return to consecutive signs

Repeat the real function of §3 periodically on the actual interval. At retained primitive roots the period means are the prescribed evaluations divided by $n$. At every other nonidentity root of $F$ the mean over a joint period is zero by coprimality with $Q_I$. Indeed no higher power of a selected prime is active. The mean at one is zero. Since $Q_I=P^{O_d(1)}$, the normalized Legendre moments differ from the corresponding period means times the continuous polynomial averages by at most $k^{O_d(1)}/n$ by partial summation. The polynomial averages vanish in every positive degree in this basis. The target at every omitted root has modulus at most $2p_i^E/n=O_\beta(1/P)$ after normalization. Paying this bound once per root could lose the slack.

Use instead the entire period $Q$ and add for each omitted $p_i$ the centered function $p_i^E f_i(x)/n$. Its sup is $O_\beta(1/P)$ and it imposes the correct period mean at that prime without altering any retained one. The remaining discrepancies are at most $k^{-380}$ from the targets following (3), $\exp(-(2-o(1))P^2)$ from (6), and $k^{O_d(1)}/n$ from incomplete periods. The normalized Gram matrix on all the modes is $I+O(k^{O(1)}/n)$ and their sup norms are $O(k)$, with at most $k^2$ modes. As in Part A §4 its inverse has bounded row sum norm. Applying that inverse and the conjugate transpose of the unnormalized rows to the discrepancies gives a real correction of sup norm $o(1)$ by conjugate symmetry. The fixed slack survives. Matching these normalized moments is exactly equality of the remainders modulo $F$ over the reals, by Taylor expansion and nonsingular triangular basis change at each root.

Apply the rounding lemma of Part A to the integral remainder of $B_*$. The resulting word passes (I) since $F$ is divisible by $Y^k$. Its ordinary order is exactly $\kappa$ if any prime was omitted. If every prime was retained it has order at least $k$. Since $c_{s+1}/c_s=(2s+1)/(2s+2)$, the sequence decreases strictly. Together with §2 this proves Theorems 1 and 2.

### 7. Size and intersections of moduli

Suppose a word passes at $M$ and has actual order $j<k$. Comparing the first nonzero coefficient at one in (I) gives
$$
              M\mid W^{[j]}(1),\qquad 0<|W^{[j]}(1)|\le\binom n{j+1}.
$$
Here $W^{[j]}$ denotes the Taylor coefficient. The division follows by expanding $X^M-1$ with leading term $MY$ and cancelling preceding zeros. Thus for $k\le n/2$ and $M>\binom nk$, a pass already forces the full order. Theorem 1 reaches $(1-o(1))k\log n$ in the logarithm of the modulus. There is no analogous assertion for all levels of one prime without a size limit.

For several prescribed moduli, intersecting (I) is the same as using their lcm. In $R=\mathbb Z[Y]/Y^k$, a polynomial belongs to the ideal of $X^M-1$ if and only if this holds after localization at every prime, by finite generation of the additive quotient. At a prime $p$, replacing $M$ by $p^{\nu_p(M)}$ gives the same ideal by a geometric sum with unit constant term. Locally these ideals are nested, proving the assertion. This also explains precisely the role of cross-prime compatibility. The obstruction is finding one bounded sign polynomial. For a given word, the integral congruences glue automatically.

## Part C. Forcing the maximum order with two primes

### 1. A finite trace lemma

Let $p$ be an odd prime. Let $g:\mathbb F_p\to\mathbb Z$ satisfy
$$
 \sum g=0,\quad |g(0)|=|g(1)|=1,\quad g(x)\in\{0,\pm2\}\ (x\ne0,1).
$$
Write $m+1=|\operatorname{supp}g|$ and let $t$ be the first integer $j\ge0$ for which $\sum_x g(x)x^j\ne0$ in $\mathbb F_p$. Vandermonde gives $1\le t\le m\le p-1$.

**Trace lemma.** If positive integers $b,l$ satisfy
$$
 2l(m-t)+|bp-2lt|+b<m,                                      \tag{1}
$$
then $m=t$, $2m$ divides $p-1$ or $p+1$, and up to global sign
$$
 g(x)=\sum_{\substack{z^{2m}=1\\(2+z+z^{-1})/4=x}}z^m,     \tag{2}
$$
where $z$ ranges over the algebraic closure, and $z^m=\pm1$ is read as an integer. Conversely the divisibility condition gives such a row with first nonzero moment in degree $m$ modulo $p$.

**Proof.** Over $\mathbb F_p$ let $U=\prod (X-x)^{\max(g(x),0)}$ and $V=\prod (X-x)^{\max(-g(x),0)}$. Their degrees are both $m$ since the absolute sum is $2m$. Newton's identities for the two multisets through degree $t<p$ give $\deg(U-V)=m-t$. Make the substitution $X=(2+z+z^{-1})/4$. The polynomials $(4z)^m U(X)$ and $(4z)^m V(X)$ are monic squares $A^2$ and $B_1^2$. The endpoint factors are $(z\pm1)^2$ and other factors occur twice. The monic $A,B_1$ have degree $m$, no common root and simple roots. Each interior root occurs with its inverse. Each of $1,-1$ occurs just once in their product, and reversal of degree $m$ fixes one of $A,B_1$ and negates the other since only one contains $z-1$.

The degree of $A^2-B_1^2$ is $2m-t$. Thus $\deg(A-B_1)=m-t=:e$, and reversal gives
$$
 (A+B_1)/2=z^t H(z),\qquad (A-B_1)/2=\pm H^*(z),\qquad H^*(z)=z^e H(1/z).
$$
Here $H$ is monic of degree $e$ with $H(0)\ne0$, and $H,H^*$ are coprime. Consequently
$$
 A B_1=z^{2t}H^2-(H^*)^2.                                 \tag{3}
$$
Every root of (3) has $z^p=z$ or $z^p=z^{-1}$ by its quadratic equation over the ground field. At every such nonzero root, one of the Laurent polynomials
$$
 z^{bp\pm b-2lt}(H^*)^{2l}-H^{2l}
$$
vanishes, since $(H^*)^{2l}=z^{2lt}H^{2l}$ there. Each exponent span is at most the left side of (1). After shifting by a monomial each nonzero polynomial has fewer than $m$ nonzero roots. Since together they cover $2m$ distinct roots, one vanishes identically. Coprimality and the unit constant term of $H^*$ force $H$ constant. Thus $AB_1=z^{2m}-1$, and a primitive root implies the asserted divisibility. The two factors are $z^m-1,z^m+1$ in some order. Their roots give the two signs of (2) with the singleton fibres at $z=1,-1$.

Conversely, the divisibility makes the trace in (2) field-valued. The two singleton fibres are $z=\pm1$ and all others have two elements with equal weights. There are $m$ of each sign on the source group. To compute moment $j$, expand $z^m(2+z+z^{-1})^j/4^j$ over that group. All exponents for $j<m$ are strictly between 0 and $2m$, and the two extreme terms at $j=m$ give $4m/4^m\ne0\bmod p$. This proves the lemma.

### 2. Forcing the support

Use progression (III) and the notation and hypotheses of Theorem 4, including $a\in\mathbb Z$, $a\ge2$ and $2\le\rho\le U_a-\eta_0$. Write $L=\log P$. Take any sign word with order at least $K-\lfloor cP\rfloor$, with $c>0$ small. Write $p=p_i$ and $v_x$ for the signed sum on residue $x\bmod p$. In $\mathbb Z[\zeta_p]$ the root value is divisible by $(1-\zeta_p)^{E(p-1)+t_{\min}}$ where
$$
 t_{\min}=m_1^0-E(p-P)-\lfloor cP\rfloor.
$$
This is positive for large $P$ since $\log B\sim P$ by the prime number theorem, giving $E\sim P/L$. For $\log B$ the higher powers cost only $O(\sqrt P\log^2 P)$ since they are $O(P)$ in size. Put $\gamma_i=p_i^{E+1}/C=1+o(1)$.

Part B (1) with $r=t_{\min}$ gives $v_x=p^E g_x$ with $\sum g=0$ and moment order $t_i\ge t_{\min}$. The entry $g_x$ is odd exactly at $0,1$ because $n\equiv2\bmod p$ is even. Also $|g_x|\le\rho/\gamma_i+p^{-E}<3$. Write $m_i+1$ for the support of the divided row, as in §1. Vandermonde gives
$$
 m_i/p_i\ge t_i/p_i\ge\theta-c-o(1).
$$

Put $q_i=(m_i-1)/p_i$, the proportion of sites of size 2. Score each such site by the sign of its entry, other sites by zero. The normalized correlation of the sum of the two scores with the sign word is $2(\gamma_1 q_1+\gamma_2 q_2)/\rho$. The mean absolute sum of scores on a complete CRT period is $q_1+q_2-q_1q_2+O(1/Q)$ since each score has mean at most $1/p_i$ in absolute value. Replacing the complete average by the actual interval costs $O(Q/n)$. Hence
$$
 \rho\ \ge\ \frac{2(q_1+q_2)}{q_1+q_2-q_1q_2}-o(1).        \tag{4}
$$
The right hand function is strictly increasing in either positive argument. At $(u,\theta)$ it equals $U_a$. Thus there is $\delta>0$ such that for all sufficiently small $c$, both $m_i/p_i\le u-\delta$ for large $P$. This follows also by first taking a small neighborhood of $(u,\theta)$ on which the price exceeds $U_a-\eta_0/2$, then decreasing $c$.

Use (1) with $b=1,l=a$. The left side minus $m_i$ is
$$
 (2a-1)m_i-p_i+2\max(0,p_i-2at_i)+1.
$$
This is negative on taking $4ac<(2a-1)\delta/2$. Consequently $m_i=t_i$ and $2m_i\mid p_i\pm1$. In the band $[\theta-c-o(1),u-\delta]$ the only possible limit $1/(2l)$ with positive integral $l$ is $\theta$, decreasing $c$ further if needed. The integer $l$ is bounded, so eventually $m_i=t_i=m_i^0$. For $2a>2$ the sign of $p_i\pm1$ is then uniquely determined. Thus every such word has exactly the trace rows up to two independent signs.

At $P$ a nonzero moment at $m_1^0<p_1-1$ gives root valuation exactly $K$. A word of higher order is impossible. This proves $s(n)\le K$.

### 3. The rational threshold

For $i=1,2$ choose a sign on (2) to give a row $g_i$ at $m_i^0$. Let $\rho_*$ be the least sup norm of a real function on the uniform product of the two prime fields with conditional averages $\gamma_i g_i(x_i)$, minimized also over these signs. It is finite and rational. Concretely, for each sign choice, maximize
$$
 \frac{\gamma_1 p_1^{-1}\sum_{x\in A}g_1(x)-\gamma_2 p_2^{-1}\sum_{y\in B'}g_2(y)}
 {a_1+a_2-2a_1a_2},\qquad a_1=|A|/p_1,\quad a_2=|B'|/p_2,           \tag{5}
$$
over pairs with positive denominator. Then take the smallest maximum. For fixed sizes choose largest entries for $A$, smallest for $B'$. To see sufficiency, shift a matrix bounded by $\pm R$ by $R$, obtaining nonnegative cells of capacity $2R$. The prescribed shifted row and column sums are nonnegative if (5) holds through $R$, using empty and full sets. The cut between a source-side set $A$ of rows and a source-side set $B'$ of columns has precisely the inequality (5) after dividing by $p_1p_2$. The remaining zero-denominator cuts hold by centering. The max-flow min-cut theorem [8] yields the matrix.

A sign word as in §2 gives a matrix by summing signs in each CRT cell and multiplying by $Q/n$. Its conditional averages are $\gamma_i g_i/\rho$ and its sup norm at most $1+Q/n$. Multiply by $\rho$ to obtain $\rho_*\le\rho(1+Q/n)$. Thus if the latter quantity is strictly smaller than $\rho_*$ no word has order at least $K-\lfloor cP\rfloor$.

For the limit, use the same scores as in (4) on the real table to give $\rho_*\ge R_a-o(1)$. For the other side define independent ternary variables by randomizing each coordinate value $x$ to $Z_i=\operatorname{sgn} g_i(x)$ with probability $|g_i(x)|/2$ and otherwise zero. Each variable is symmetric with active probability $m_i^0/p_i\to\theta$. Take the conditional expectation of $R_a\operatorname{sgn}(Z_1+Z_2)$ given the original pair of coordinates, taking sign zero at zero. Its conditional mean given $x_i$ is $R_a(1-m_{3-i}^0/(2p_{3-i}))g_i(x_i)/2=\gamma_i g_i(x_i)+o(1)$ uniformly. The separate errors are centered. Adding their negatives gives exact marginals with norm at most $R_a+o(1)$, as required.

### 4. A common realization for the two-prime progression

We prove a version that also applies to the four progressions in Theorem 5. In this section $p_1,p_2$ are the selected primes and $q$ is a variable prime power. For fixed $0<\delta<1/2$ take $1+\delta\le\rho=O(\log P)$ and write
$$
          k=E(P-1)+t,\qquad 1\le t\le (P-1)/2+1+O(\log P).
$$
Suppose each selected prime has an integral row $g_i$ of sum zero whose odd entries occur exactly at the two classes with odd sizes. Require
$$
 t_{p_i}=p_i^E\sum_x g_i(x)\zeta_{p_i}^x
            \in (1-\zeta_{p_i})^k\mathbb Z[\zeta_{p_i}].
$$
Set $\gamma_i=p_i^{E+1}/C$. If a real table on the uniform product of the two fields has conditional means $\gamma_i g_i(x_i)$ and sup norm at most $\rho-P^{-30}$, then eventually a sign word of order at least $k$ exists.

Write $h=\log n\sim P\sim\sqrt{k\log k/2}$, $\ell=\log k$, $Y=X-1$. Form
$$
 c_q=k\log p/\varphi(q),\quad b_q=\left\lfloor(1+\ell^{3/2}/h)c_q/h+3/5\right\rfloor,\quad
 W=Y^k\prod_{q=p^b}\Phi_q^{b_q}.
$$
By Part A an integral residue modulo $W$ congruent to $G_n=1+\cdots+X^{n-1}$ modulo 2, represented by length-$n$ real coefficients of sup norm at most $1-k^{-32}$, is eventually represented by signs of that length.

Only $q=O(P)$ are active ($b_q>0$), since $\varphi(q)\ge q/2$ and $c_q\ge(.4-o(1))h$. Also $b_q\le 3c_q/h$ on active orders. The degree is $O(P^2)$ by summing $\log p$ over prime powers. Put $D_0=Y^k\prod_{q\mid B}\Phi_q^{b_q}$, using only prime powers in the product. Every active dyadic divides $B$. Each selected prime is active simple, since $c_{p_i}/h\to1$. No higher power of either is active. Every other active $q\nmid B$ has
$$
 c_q<k\log(w)/(w-1)\le h-2000L
$$
for large $P$. Indeed $c_P<h$ because $k/(P-1)\le E+1/2+O(\log P/P)$ and $h=(E+1)\log p_2+\log\rho$. The derivative of $k\log x/(x-1)$ is $-1+o(1)$ on $[P,w]$. Thus each such order is simple, and all active orders outside $D_0$ have different odd prime bases since the next power divides $c_q$ by at least 3. Call the set of simple orders outside $D_0$ the set $U$.

Modulo 2, $D_0$ divides $G_n$. The dyadic factors together with $Y^k$ use multiplicity $k+O((k/h)\log P)<P^3-1$ at 1. Odd prime powers dividing $B$ have disjoint primitive roots in characteristic two, each occurring to multiplicity at least $P^3$ in $G_n$. Let $Z$ be an integral lift of the quotient. For $\zeta=\zeta_q$, $q\in U$, the ideal generated by $D_0(\zeta)$ has exponent
$$
 e_q=k+\sum_{s=p^j<q,\,s\mid B}\varphi(s)b_s
$$
in $1-\zeta$, by the prime-power geometric sum formula and the unit resultant for orders whose ratio is no prime power. At each nonselected $q\in U$, reduce $D_0(\zeta)Z(\zeta)$ in the power basis modulo $2p^{\lceil e_q/\varphi(q)\rceil}$, getting $t_q$ congruent modulo $2D_0(\zeta)$ and bounded in each embedding by $nP^{-1900}$. Indeed each lower order contributes at most $3(c_q/h)\log p$ to the log bound, so the total loss including the ceiling and the factor $\varphi(q)$ is $O(\log q)$ with constant at most 6 eventually.

The selected values have valuation at least $k$ by hypothesis. They agree with $G_n$ modulo 2 by the odd classes. For residue $+2$ these are $0,1$, and for $-2$ they are $p_i-2,p_i-1$. In both cases they are consecutive. Since the ideal $D_0(\zeta)$ is supported at an odd prime these values too agree with $D_0(\zeta)Z(\zeta)$ modulo $2D_0(\zeta)$. Pairwise unit resultants on $U$ give an integral polynomial $V$ such that $D_0(Z+2V)$ has each prescribed value. Its residue modulo $W$ is the target of the rounding lemma. Its jets throughout $D_0$ vanish and it has the required parity.

Divide the given table by $\rho$, giving norm at most $1-P^{-30}/\rho$. Extend it periodically by CRT to the interval $[0,n)$. Its complete-period means against the selected roots equal $t_{p_i}/n$ by the conditional means. The average at 1 is zero, and every remaining active order is coprime to $Q$, giving zero complete average also there.

For each root $\zeta$ of $W$ take rows $\zeta^s P_j(s/n)$ with $0\le j$ below its multiplicity and $P_j$ shifted orthonormal Legendre polynomials on $[0,1]$. These are an equivalent system for the residue by confluent interpolation. Use averages divided by $n$. On any period the incomplete sums of the centered means times a root are $O(Qq)$ after subtracting their complete average. Partial summation costs a polynomial in $P$ by the Legendre sup norm and Markov's inequality. All nonconstant polynomial weights here have zero desired and complete Fourier mean. Hence the row errors are at most $n^{-1}P^{O(1)}+P^{-1900}$. The normalized row Gram matrix differs entrywise from the identity by $n^{-1}P^{O(1)}$, by Riemann sums at a common root and geometric sums with separation $\gg P^{-2}$ otherwise. With $O(P^2)$ rows its inverse has bounded row sum norm. Applying this inverse and the conjugate transpose of the unnormalized rows to the errors gives a real correction by conjugate symmetry, with sup norm $n^{-1}P^{O(1)}+O(P^{-1890})$. In fact each summand costs at most a polynomial factor $O(k)$ from the Legendre sup norm and the inverse row sum, and there are $O(P^2)$ rows. Since $P^{-30}/\rho\gg P^{-30}/\log P$ and $k\sim P^2/\log P$, this leaves more than the required $k^{-32}$ margin. The rounding lemma yields actual signs. The factor $Y^k$ of $D_0$ gives order at least $k$.

For Theorem 4 take $k=K$ and the optimal table of §3. Part B (1) gives the needed valuations since $E(p_i-1)+m_i^0\ge K$. The inequality $\rho\ge(1+3/K)\rho_*$ gives a gap of at least $3\rho_*/K>P^{-30}$, as $\rho_*\to R_a>0$. The word thus obtained has order exactly $K$ by §2. This proves Theorem 4.

### 5. The two intervals and the jump

For $a=2,3$ the congruence requirement holds for both primes as soon as $P>3$. We obtain $(R_2,U_2)=(16/7,7/3)$ and $(R_3,U_3)=(24/11,11/5)$. A compact subinterval admits a fixed $\eta_0$ at the upper end and a fixed positive gap above $R_a$. Since $\rho_*\to R_a$, the positive test of Theorem 4 applies eventually throughout that subinterval. This proves Theorem 3.

For general fixed $a$ under the same hypotheses as Theorem 4, choose two lengths on the progression with ratios nearest to $(1-1/K)\rho_*$ and $(1+4/K)\rho_*$. Both target ratios lie strictly inside the tested range eventually. The mesh $BQ/C\le P^{-10}$ and $Q/n$ are $o(1/K)$. The lower ratio therefore passes the strict exclusion and the upper one gives equality at $K$. The maxima differ by at least $\lfloor cP\rfloor+1$ over a relative length increment $O(1/K)$. This comparison does not imply monotonicity.

The support condition matters. At $p=37$ the row in the finite checks has $17$ nonzero entries and first nonzero moment of degree $10$ modulo $37$. Thus support below half the prime and moment order above a quarter do not alone force $m=t$. The inequality (1) uses more information.

## Part D. Minimum supports at the two primes

### 1. The rule up to ratio $11/4$

Use the primes $P<q$, $Q=Pq$ and $B,E,C$ of Theorem 5. Recall that $P^{10}\le C/(BQ)<qP^{10}$.
Require $B\mid n$, $n\equiv\pm2\bmod P$, $n\equiv\pm2\bmod q$ independently. Define
$$
 \gamma=P^{E+1}/C,\quad \rho=n/C,\quad b=E(q-P),\quad h_p=(p-1)/2.
$$
Here $E\sim P/\log P$, $\gamma\to1$ from below, and $b\to\infty$ with $b=o(P)$. Fix $0<\delta<1/2$. In this part $1+\delta\le\rho\le11/4$.

Use the following list for each prime $p=P,q$. Write $M_p(t)$ for **one less than the minimum support** of an integral row $g$ on $\mathbb F_p$ with $\sum g=0$, $g(0),g(1)\in\{-1,1\}$, other entries $0,\pm2$, and
$$
           \sum_x x^j g(x)=0\bmod p \quad (0\le j<t).
$$
Use $1\le t\le h_p+1$. The list is nondecreasing. Vandermonde gives $M_p(t)\ge t$. The trace construction in Part C (2) gives $M_p(t)\le h_p+1$, since $2(h_p+1)=p+1$. It also gives $M_p(t)\le u_p$ whenever $t\le u_p=(p-(-1)^{h_p})/4$. In particular $M_p(1)=1$. No assumption about minimizers between these points is required.

For $b+1\le t\le h_P+1$, put
$$
 m_1=M_P(t),\quad m_2=M_q(t-b),\qquad
 d_i=\frac{\lfloor m_i/2\rfloor}{p_i},\quad
 e_i=\frac{\lfloor(m_i-1)/2\rfloor}{p_i},\qquad (p_1,p_2)=(P,q).
$$
With $D(0,0)=0$ define
$$
 D(x,y)=\frac{2(\gamma x+y)}{x+y-2xy},\qquad
 R_t=\max\{2\gamma,\ 2\,\mathbf1_{m_2\ge2},\ D(d_1,e_2),\ D(e_1,d_2)\}.       \tag{1}
$$
In particular $R_{b+1}=2\gamma$, since $M_q(1)=1$ and hence $d_2=e_2=0$. All these thresholds are rational and nondecreasing in $t$.

**Low range.** For all sufficiently large $P$ in this family the following hold.

* $E(P-1)+1\le s(n)\le E(P-1)+h_P+1$.
* For every $b+1\le t\le h_P+1$,
$$
\begin{split}
 s(n)\ge E(P-1)+t &\ \Longrightarrow\ \rho+Q/C\ge R_t,\\
 \rho\ge R_t+P^{-30} &\ \Longrightarrow\ s(n)\ge E(P-1)+t .
\end{split}                                                        \tag{2}
$$
* If $\rho<2\gamma-Q/C$, then $s(n)=E(P-1)+1$. Thus off the strips $[R_t-Q/C,R_t+P^{-30})$ the exact answer is
$$
 s(n)=E(P-1)+\max\big(\{1\}\cup\{t:b+1\le t\le h_P+1,\ R_t\le\rho\}\big).
                                                                        \tag{3}
$$
At most $O(P)$ individual lengths in the stated range and all four progressions combined are left open. Section 5 gives an elementary way to choose a progression avoiding every strip, with a choice independent of the lists $M_p$.

### 2. Necessity and reduction to supports

Part B (1) shows that a word of order at least $E(p-1)+t'$ with $0<t'<p-1$ gives signed totals divisible by $p^E$ at $p=P$ or $q$. The divided row $g_p$ has exact sum zero and the required vanishing field moments below $t'$. In the stated height range $|g_p|\le n/p^{E+1}+p^{-E}<3$. The count of sites in a class is odd at exactly two consecutive classes, either the first two or the last two. Translate to $0,1$. The binomial theorem preserves each initial set of vanishing moments under translation.

For $t'=2$ at $P$ at least one entry has size two since the two singletons alone cannot annul the linear moment. Hence $\rho\ge2\gamma-\gamma/P^E\ge2\gamma-Q/C$. To prove the upper bound we use a quadratic character transform. For either prime, if $t'>h_p$ define
$$
 z(a)=p^{-1}\sum_x g_p(x)\chi(x-a)
$$
with $\chi$ the quadratic character, zero at zero. Euler's criterion shows integrality. The sum is zero. For parity use $\chi(x-a)\equiv1\bmod2$ except at $x=a$, the zero sum and odd $p$. As in Part B §3 character autocorrelation gives
$$
 g_p(x)=\sum_a z(a)\chi(x-a),\qquad
 \sum z^2=\sum g_p^2/p<4.
$$
In general, if $z$ is a centered integral row, its convolution in the preceding formula is centered and has the same parity at each site. Its moment at every degree below $h_p$ vanishes modulo $p$ by Euler's criterion. Its moment at $h_p+j$ for $0\le j<h_p$ is
$$
          -\binom{h_p+j}{h_p}\sum_a z(a)a^j\pmod p.                  \tag{4}
$$
Indeed, expand after translating by $a$. Only exponent $p-1$ has nonzero sum against counting measure among the resulting positive exponents below $2(p-1)$. For the row above, $\sum z^2<4$ and the two odd sites force $z=\pm(\delta_0-\delta_1)$. Thus (4) is nonzero at $j=1$. At $P$ this excludes any word with $t'\ge h_P+2$, by applying the condition just at $h_P+2$.

For $t\ge b+1$ apply the row condition at both $P,q$ with $t'=t,t-b$, respectively. Consider a real table on the uniform product of the two fields with conditional means $\gamma g_P$ and $g_q$. Multiplying its CRT-cell sign sums by $Q/C$ gives such a table from the word with sup norm at most $\rho+Q/C$. Translation in either field just permutes the table.

If $m+1$ is the support of a row then up to global reversal its endpoint signs are $(-1)^m,1$. There are $\lfloor(m-1)/2\rfloor$ positive doubles and $\lfloor m/2\rfloor$ negative doubles. This follows from exact centering. Every histogram at support $m+1$ can be reduced to the one at support $m$, with the convention just chosen, by a doubly stochastic average on **two** entries. When $m$ is even replace $(1,-2)$ by $(-1,0)$. When $m>1$ is odd replace $(-1,2)$ by $(1,0)$. Use mixing weights $1/3,2/3$ and interchange outputs if needed. A global reversal commutes with the operation. Iterate and permute to the entries of an actual minimum-support row with the corresponding orientation.

Applying such an averaging matrix along one coordinate of the real table preserves the other conditional means and cannot increase the sup norm. Only its final row has to meet the arithmetic constraints. Thus the smallest common bound is achieved using minimum support at each prime. The averaging works on a real table and does not preserve a choice of signs.

### 3. Evaluation of the table bound

For fixed orientations write $f_1=\gamma g_P,f_2=g_q$ and let $U_i(x)$ be the sum of the largest fraction $x$ of the values of $f_i$, divided by $p_i$. Interpolate linearly between successive fractions. Use $V_i$ for the same function of $-f_i$. A real table of bound $R$ exists precisely when
$$
 U_1(x)+V_2(y)\le R(x+y-2xy)\qquad(0\le x,y\le1).                 \tag{5}
$$
This is the capacity cut in Part C (5). Interpolation adds no constraints because the difference is bilinear on each rectangle.

Taking complements exchanges $U,V$ on both sides. For either orientation, the only cuts needed have both fractions at most $1/2$, using both the displayed pair and its simultaneous sign reversal. Indeed if $x>1/2$ and $y\le1/2$ one improves the left side and decreases or preserves the right side by moving $x$ to the fraction of strictly positive entries. This fraction is $\le1/4+O(1/P)$ since $m_i\le h_{p_i}+1$. The other mixed case is identical. In the lower square also truncate either variable at its own positive fraction.

The axes force $R\ge2\gamma$ since $m_1\ge b+1$. They also force $R\ge2$ if $m_2\ge2$. When $m_2=1$ the second row has height one, already covered by $2\gamma$ eventually. For these lists the singleton entries of magnitude one can be omitted from the maximizing fractions. To prove this, test (5) at any $R$ satisfying the axis and double-entry cuts. If both $t\le u_P$ and $t-b\le u_q$, every positive fraction is at most $1/8+O(1/P)$. Thus $R(1-2y)>1$, and similarly in $x$. If either bound on $t$ fails, both $m_i/p_i\ge1/4-o(1)$ by Vandermonde and $b=o(P)$. Both signs then have double-entry fractions at least $1/8-o(1)$. Choosing just those sites yields $R\ge16/7-o(1)$, by the formula $D$ at these sizes and $\gamma\to1$. For example at unit scale $D$ increases in each positive argument, and changing scale costs $o(1)$ uniformly on this compact rectangle. Now $y\le1/4+O(1/P)$ gives $R(1-2y)>1$ again. On a segment adding singleton entries, the slope of the left side in $x$ is at most one. The slope of the right side exceeds one. The same holds in $y$, proving the claim uniformly.

The surviving rectangles consist just of one sign of doubles from each row. Their four corners suffice by bilinearity. Aligning the two larger double counts on the same sign gives the two cross corners in (1). The opposite alignment includes the entire rectangle with sides $d_1,d_2$ and so costs at least as much. This proves (1), including monotonicity by the averaging argument. The simplification needs the indicated range of fractions and $\gamma\to1$. See the finite examples below for failures at other scales.

### 4. Attaining the bounds

For the positive implication in (2), choose minimum-support rows and their optimum table from §3. The valuation condition follows by Part B (1) with $t'=t$ at $P$ and $t'=t-b$ at $q$. Translate the rows and table back to the required odd classes. Part C §4 supplies the word.

For order $E(P-1)+1$ take both rows $\delta_0-\delta_1$ translated as needed. Put $X=\gamma g_P$ and $Y=g_q$. The centered conditional means are realized by the table
$$
 X+(R-|X|)Y/(R-\mathbb E|X|),\qquad R=1+2/P.
$$
Indeed $R-\mathbb E|X|\ge1$, so the bound is $R$. The two evaluations have valuation $E(p-1)+1$, sufficient at both primes. Part C §4 applies since $\rho\ge1+\delta$. This proves (3), because off the first strip we either have the exclusion in §2 already at $t'=2$ or a word at $t=b+1$.

### 5. Removing exceptional lengths by a prime multiplier

Each strip has width in $n$ at most $C P^{-30}+Q=o(B)$ since $C/B<qP^{10}Q$ and $\log B\sim P$. It meets at most one multiple of $B$, proving the $O(P)$ bound for the whole family. Even before computing either list, there are only $O(P^2)$ possible prices in (1). Enumerate every pair of double counts, including both axes. Include also $2r\gamma$ for all integers $1\le r\le P$. For each candidate center $R$, test the multiples of $B$ in $[CR-Q,CR+CP^{-30})$. Each positive multiple $n$ found there has $0<n/B\le P^{14}$ eventually in the logarithmic range of Theorem 5. At most four primes strictly between $P^3$ and $2P^3$ divide any such quotient. The prime number theorem gives $\asymp P^3/\log P$ primes in that interval, more than the $O(P^2)$ forbidden ones. Choose the first one $l$ dividing none of the detected quotients. One can restrict the search for multiples to $\rho\le P^{1/2}$, since this includes the needed range and the quotient bound still holds.

Then on $lB\mid n$ with the original selected residues **no strip is met**. This changes neither $E$ nor the factors used in Part C §4. The step for each residue pair is at most $2CP^{-7}$. The multiplier can be found by rational arithmetic and trial division in time polynomial in $P$, given the calibration. The original $O(P)$ bound uses the actual lists.

## Part E. Two adjacent orders at the half threshold

### 1. Coincidence or separation

**Adjacent orders.** Use the pair and residues of Part D. Put $K_0=E(P-1)+h_P$, $K_1=K_0+1$. Compute $r_0,r_1$ by Part D (1) with $(m_1,m_2)=(h_P,h_q)$ and $(h_P+1,h_q)$ respectively. Both tend to $8/3$. For $1+\delta\le\rho\le11/4$, eventually

1. If $\rho+Q/C<r_0$ then $s(n)\le E(P-1)+b+\lfloor(3q+1)/8\rfloor$.
2. If $\rho\ge r_0+P^{-30}$ and $\rho+Q/C<r_1$ then $s(n)=K_0$.
3. If $\rho\ge r_1+P^{-30}$ then $s(n)=K_1$.

The difference $r_1-r_0$ is **zero** if the primes are incongruent modulo four. If they agree it is $(16/9+o(1))/P$. Thus agreeing residues give many actual lengths with maximum exactly $K_0$ in a narrow interval, while in the mixed case the jump goes straight over this order outside the error strip. In the mixed case at most one multiple of $B$ can be in the strip. The test is conditional on the given bounded-gap pair.

### 2. The support at each order

For $p$ either prime, put $h=(p-1)/2$. For
$$
                   (3p+1)/8 < t \le h
$$
one has $M_p(t)=h$. The upper bound comes from $2h=p-1$. Any smaller $m$ would have first nonzero moment in degree $t'\in[t,m]$. In Part C (1) take both integer parameters equal to one, giving excess $m+p-4t'+1<0$. Rigidity yields $m=t'$ and $2m\mid p\pm1$, impossible between this lower bound and $h$. Also $M_p(h+1)=h+1$ by Vandermonde and the other trace. At $t_* = b+\lfloor(3q+1)/8\rfloor+1$ both primes are already in the first case, as $b=o(P)$. At $t=h_P+1$ the second is still in the first case, since $b$ tends to infinity. Thus the price stays exactly $r_0$ throughout $t_*\le t\le h_P$, and then is $r_1$. Apply Part D (2).

### 3. Comparing the thresholds

Throughout this comparison the axes are strictly cheaper, and $D$ of Part D has both partial derivatives tending to $16/9$. At a prime $p\equiv1\bmod4$, the two fractions $d,e$ of doubles at mass $h_p$ are $((p-1)/(4p),(p-5)/(4p))$. Raising the mass by one increases $e$ by $1/p$ and holds $d$ fixed. At $p\equiv3\bmod4$ both start at $(p-3)/(4p)$ and raising the mass increases $d$ by $1/p$.

If $q\equiv3\bmod4$ the two second-coordinate fractions coincide, so only $d_1$ matters at the first prime. If $q\equiv1\bmod4$ the maximizing corner in both cases is $(e_1,d_2)$. This is immediate when $e_1=d_1$. When $e_1<d_1$, compare with $(d_1,e_2)$. At $(1/4,1/4)$ the difference $D_y-D_x=(16/3)(1-\gamma)$ and the two partial derivatives have bounded variation $O(1/P)$ over these corners. The gain for increasing the second coordinate is $D_y/q+O(P^{-2})$ and the cost of decreasing the first is $D_x/P+O(P^{-2})$, evaluating derivatives at $(1/4,1/4)$. Here $1-\gamma\asymp1/\log P$ under the gap bound and $q-P\ge2$. The gain strictly exceeds the cost. Hence only $e_1$ matters. This proves the claimed zero or positive difference.

The step of each progression in $\rho$ is at most $P^{-10}$ even without the multiplier. An interval of width comparable to $1/P$ therefore contains $\gg P^9$ lengths. The $P^{-30}$ gap and the $Q/C$ endpoint allowance do not affect this count.

## Part F. Higher ratios and short signed multisets

### 1. The rule above $11/4$

Use Part D §1 with a different range of $\rho$. Write $L=\log P$, $K_0=E(P-1)+(P-1)/2$. For integers $1\le T<P$ let $J_P(T)$ be the largest $s$ for which there is a row of integers $z$ on $\mathbb F_P$ satisfying
$$
 \sum z=0,\quad z\text{ odd precisely at }0,1,\quad \sum |z|\le2T,\quad
          \sum_x x^jz(x)=0\bmod P\quad(0\le j<s).                    \tag{1}
$$
Here the positive mass of $z$ is half its absolute sum. In the range used below $T=O(L)$. One can enumerate a positive and a negative multiset of size at most $T$ each, even with repetitions. The finite test costs at most $P^{O(T)}$ arithmetic operations.

**High range.** Fix $0<\delta<1/2$. Suppose
$$
        11/4\le\rho\le (1/2-\delta)\log_2 P,\qquad
        T=\lfloor\rho/(2\gamma)\rfloor .
$$
Omit the intervals $[2r\gamma-Q/C,\ 2r\gamma+P^{-30})$ for integers $r\ge2$. Then, eventually,
$$
                       s(n)=K_0+J_P(T).                              \tag{2}
$$
In the range $\rho\le(1-\delta)L/\log L$ there is the simpler formula
$$
  J_P(T)=
  \begin{cases}
     T&\text{if }P\equiv\pm1\bmod 2T,\\
     T-1&\text{otherwise.}
  \end{cases}                                                        \tag{3}
$$
There is no need to test a simultaneous list at $q$ in either formula. Its required moments are far enough below half and its two-site input at $q$ can be fitted without raising the common bound, except for the first step, whose actual price is already below $11/4$. Consecutive values in (3) can differ by zero, one or two. In particular with $T=4$ the maximum increases from $K_0+3$ to $K_0+4$ just when $P\equiv\pm1\bmod8$. At $T=5$ the maximum is $K_0+5$ if $P\equiv\pm1\bmod10$ and $K_0+4$ otherwise. Its change from $T=4$ also depends on $P\bmod8$.

### 2. Necessity

Write $p=P$ and $h=(p-1)/2$ in §§2–4. A row $z$ of (1) with positive and negative mass $r$ cannot have vanishing moments through $r$, since $r<p$ and Newton identities would give identical positive and negative multisets. The difference $\delta_0-\delta_1$ gives $s=1$, so $1\le J_P(T)\le T$. The domain matters. At $T=P$, the row $P(\delta_0-\delta_1)$ would annul every moment modulo $P$. Suppose a word has order at least $K_0+J_P(T)+1$. Part B (1) supplies a translated integral row $g$ of zero sum, odd precisely at 0 and 1, with field moments below $h+J_P(T)+1$ zero. Its height is at most $\rho/\gamma+p^{-E}$ and hence at most $H=2T+1$ by the omitted interval at $r=T+1$. The transform $z(a)=p^{-1}\sum_xg(x)\chi(x-a)$ of Part D §2 is integral with the correct parity and sum, $\sum z^2\le H^2$ and $g(x)=\sum_a z(a)\chi(x-a)$. Its field moments vanish below $J_P(T)+1$ by Part D (4), whose binomial coefficients in these degrees are units.

To turn height into a bound on mass, suppose $\sum|z|\ge H+1$ and choose a set $A$ of at most $H+1$ nonzero sites of total absolute weight at least $H+1$. Write $d=|A|$ and
$$
        W(x)=2^{-d}\prod_{a\in A}(1+\operatorname{sgn} z(a)\chi(x-a)).
$$
The quadratic character sum for $j$ distinct linear factors is bounded in absolute value by $(j-1)\sqrt p$. This follows also by counting the points of the double cover $y^2=\prod(x-a)$ using Riemann–Hurwitz [9] and Weil's smooth curve bound [10]. The smooth projective model has genus $\lfloor(j-1)/2\rfloor$ with one point at infinity for odd $j$, two for even $j$ since the product is monic. Expansion gives
$$
 \sum W\ge p/2^d-d\sqrt p,\qquad
 |\sum_x W(x)\chi(x-b)|\le d\sqrt p\quad(b\notin A).
$$
Where $W>0$, all chosen signs agree except at their own zeros. The total weighted loss there is at most $H^2$, since $\sum |z|\le\sum z^2$. The other sites contribute at worst $-H^2d\sqrt p$ by the second sum bound. Multiplying $g\le H$ by $W$ and summing gives $\sum W\le H^2(1+d\sqrt p)$. But $d\le (1/2-\delta/2)\log_2 p$ eventually. This is impossible. Thus $\sum |z|\le H$, and by evenness at most $2T$. This contradicts the definition of $J_P(T)$. This exclusion uses neither reconstruction nor the splitting estimate of §4.

### 3. Sufficiency and the second step

Take $s=J_P(T)$ and a row attaining it of minimum mass $r=\tfrac12\sum|z|$. For $r=s$ the minimum-mass calculation in Part C §1 extends to repeated roots. Map the two sites affinely to $-2,2$ and let $F,G$ be the two monic multiset polynomials of degree $r$. They are coprime. Newton gives $F-G$ a nonzero constant. Under $X=u+u^{-1}$ the polynomials $u^r F(X),u^rG(X)$ are monic squares $A^2,B^2$, by the parity of the roots. Thus $(A+B)(A-B)$ is a nonzero multiple of $u^r$ and the monic square roots $A,B$ have degree $r$ and nonzero constant terms. Hence $A+B=2u^r$, $A-B$ is constant. The endpoint $u=1$ makes the latter constant $\pm2$. These factors split after projection exactly when $2r\mid p\pm1$, by taking a primitive $2r$th root. The trace construction in Part C (2) then attains it, after the affine change back to $0,1$, and gives $\sum z^2=4r-2$. In particular $s=r=T$ at $T=1,2,3$, and if $T\ge3$ then $s\ge3$.

Use at $P$ the target
$$
 X(x)=\gamma\sum_a z(a)\chi(x-a)
$$
and at $q$ the target $Y(y)=\chi_q(y)-\chi_q(y-1)$. Both have the required parity after removing the scale and translating. They are centered. The field moments of the first row vanish below $h+s$. Those of the second vanish below $h_q+1$, enough since $b=E(q-P)\gg L$. By Part B (1), this supplies the two integer target valuations in Part C §4 for $k=K_0+s$.

If $r=1$, the two half-plus-one rows have a common bound $8/3+o(1)$ by the randomized construction of Part C §3 with $\theta=1/2$ in its limiting calculation. Indeed $\chi(x)-\chi(x-1)$ has magnitude one twice, and magnitude two at $(p-1)/2$ sites by autocorrelation. Thus the active fractions are $(p_i+1)/(2p_i)$ tending to $1/2$. The same construction corrects the two $o(1)$ marginal errors separately. This leaves constant slack.

If $r\ge3$ take $R=2r\gamma$. Then $\|X\|_\infty\le R$. For $r=3$ we have $s=3$ and $\mathbb E|X|\le\gamma\sqrt{10}$ by the trace norm and character autocorrelation. For $r\ge4$ always $\mathbb E|X|\le\gamma\sqrt{\sum z^2}\le\gamma r\sqrt2$. In either case $R-\mathbb E|X|\ge2$ eventually. Therefore
$$
             X+\frac{R-|X|}{R-\mathbb E|X|}Y                         \tag{4}
$$
has exactly the required conditional means and norm at most $R$.

For $r=2$, $s=T=2$, take $z=\delta_0+\delta_1-2\delta_{1/2}$ in the field. Use $R=4\gamma$. Randomize $Y$ to a variable $Z$ equal to $2\operatorname{sgn}Y$ with probability $|Y|/2$ and zero otherwise. Then $\mathbb E[Z\mid y]=Y(y)$, $Z$ is symmetric by centering and $\theta=\Pr(Z\ne0)=(q+1)/(2q)$. A table for $X,Z$ of norm $R$ gives one for $X,Y$ by taking this average. In the cut criterion of Part D (5), applied to this distribution by duplicating sites to a common denominator, the second axis only needs its breakpoints $0,\theta/2,1-\theta/2,1$. The extremes use the bound on $X$. Use both signs of the first row as in Part D §3. At the first interior breakpoint the second contribution to the left side is $\theta$, and the right side is $R(\theta/2+(1-\theta)x)$. Optimizing the first set retains just the entries above $R(1-\theta)$. Taking complements accounts for the other breakpoint. The two conditions are
$$
     \mathbb E[(\pm X-R(1-\theta))_+]\le(R-2)\theta/2.                 \tag{5}
$$
Off three exceptional sites, the three characters in $X$ have each joint pattern with frequency $1/8+O(p^{-1/2})$, by the same squarefree sum estimate. Each sign of $4\gamma$ occurs with this frequency, and the other absolute values are at most $2\gamma$ off the exceptions. Thus each left side tends to $1/4$ and the right side to $1/2$. This supplies a common table in the remaining case.

In each case $r\ge2$, $\rho\ge2T\gamma+P^{-30}$ by hypothesis. All these real tables have sufficient slack for Part C §4. This proves (2).

### 4. The shorter congruence rule

The remaining question is whether $s=T-1$ is achievable at mass at most $T$ when $2T$ divides neither $p-1$ nor $p+1$. It is automatic for $T=4$ by $s=3$. For $r=T\ge5$ we give the simultaneous splitting argument. Only the closed rule (3) uses this step.

In the coordinate with odd sites $-2,2$ and at parameter $c$, consider the two monic polynomials in $X=u+u^{-1}$
$$
 F_\pm=\frac{(u^{r-1}(u+c)\pm(1+cu))^2}{u^r}.
$$
Their difference has degree at most one since it equals $4(1+c^2+cX)$. Outside $c=\pm1$ they are coprime, since a common root would give $u+c=1+cu=0$ at the same nonzero $u$. At each endpoint exactly one member has odd multiplicity, since the corresponding factor upstairs changes sign under reversal at that endpoint. Every nonendpoint multiplicity is even. Simultaneous splitting over $\mathbb F_p$ therefore gives (1) with $s\ge r-1$ by Newton. It suffices to split the two monic polynomials left after removing the fixed endpoint factors and taking square roots. The latter are linear pencils in $c$ of degrees $d_-=\lfloor(r-1)/2\rfloor,\ d_+=\lfloor r/2\rfloor$ in $X$. Indeed divide the unsquared expression by each fixed $u-1$ or $u+1$ and then by the central power of $u$, obtaining an inversion-invariant Laurent polynomial. Its leading coefficient is 1.

Solving each reduced pencil for $c$ gives two rational maps from the $X$-line to the $c$-line of degrees $d_-,d_+$. The constant and linear coefficient polynomials are coprime. In either pencil a common nonendpoint root of the two coefficients would give $u^r=\mp1=u^{r-2}$ and so $u^2=1$. At $c=0$ the upstairs roots are simple, leaving no reduced endpoint roots. The linear coefficient has degree one less with simple roots, by the forms $u(u^{r-2}\pm1)$ before endpoint removal. Thus infinity is unbranched. At $c=\pm1$ the same conclusion follows from $(u+1)(u^{r-1}\pm1)$ or $(u-1)(u^{r-1}\mp1)$. The possible double endpoint becomes at most simple after projection. Here $p>r$.

For other nonzero $c$, the derivative numerator of $u^{r-1}(u+c)/(1+cu)$ is
$$
 u^{r-2}\big((r-1)c(u^2+1)+(r+(r-2)c^2)u\big).
$$
A multiple nonendpoint root is possible at only one $X$, is double, and occurs in only one pencil. At an endpoint the derivative has order at most two, giving at most a triple upstairs root and at most a simple root after fixed endpoint removal and projection. Indeed inversion sends the quotient to its reciprocal. At a fixed point of inversion its difference from its value $\pm1$ has odd vanishing order, by comparing leading terms. This also proves the endpoint parity above. Thus each branch value gives just one transposition, and the branch loci of the two covers are disjoint.

Over the algebraic closure, each cover has transitive monodromy. The joint Galois closure has degree dividing $D=d_-!d_+!$ and is tame since $p>r$. Inertia generates the group, for the quotient by the normal subgroup generated by inertia gives an unramified cover of the projective line and hence is trivial by Riemann–Hurwitz [9]. At every branch the transposition acts in just one factor. The transpositions on each side generate a transitive subgroup and hence the whole symmetric group by connecting the underlying letters. The geometric group is therefore the full product. The arithmetic group is in that same product, so the Galois curve is geometrically connected over $\mathbb F_p$.

Riemann–Hurwitz gives $2d_\pm-2$ branch values for each pencil, or $2r-6$ in total. In the joint closure of degree $D$ each contributes $D/2$, so the genus is $1+D(r-5)/2$. Above the branch locus and $\infty,1,-1$ at most $(2r-6)D/2+3D=rD$ points are lost. By the smooth curve point bound [10], an unramified rational point outside these exclusions exists if
$$
                    p+1-(2+D(r-5))\sqrt p>rD .
$$
At this point both pencils split since all their roots are in the Galois function field and regular over finite parameters. In the range of (3) we have $r\le(1-\delta/2)L/(2\log L)$ eventually. Thus $\log D\le r\log r\le(1/2-\delta/4)L$ eventually and the inequality holds uniformly. This proves (3).

### 5. Counting the exceptions

The additional strips of §1 number $O(\log P)$ in this range. Each meets at most one multiple of $B$ by Part D §5. Their centers were included in the choice of the prime $l$ there. Thus the two rules together omit at most $O(P)$ individual lengths, and none on the indicated subprogressions. At $\rho=11/4$, when both rules apply, the maximum is $K_0+1$ by Part E and also by (2) with $T=1$. This completes Theorem 5.

## Part G. A finite example with primes 19 and 23

### 1. Forcing a short list of lengths

In a finite interval one can sometimes see the obstruction of Part B §2 directly, without estimating the size of an incomplete period asymptotically. Put
$$
           L=128\cdot9\cdot5\cdot7\cdot11\cdot13\cdot17=98\,017\,920 .
$$

**Finite lower bounds.** For positive lengths,
$$
 \begin{split}
 s(n)\ge111&\quad\Longrightarrow\quad n\ge11L=1\,078\,197\,120,\\
 s(n)\ge113&\quad\Longrightarrow\quad n\ge19L=1\,862\,340\,480.
 \end{split}
$$
Neither inequality asserts attainment at the endpoint.

Take $(k,U)=(111,11L)$ or $(113,19L)$ and suppose a word of length $n<U$ has ordinary order at least $k$. Modulo two the word equals $S_n$, with multiplicity $2^{\nu_2(n)}-1$ at one, so $128\mid n$.

Let $q=p^b$ run through $9,5,7,11,13,17$. If $q\nmid n$, evaluation at a primitive $q$th root is nonzero. Indeed, a zero would imply that $\Phi_q$ divides the word and hence divides $S_n$ modulo two, which is impossible since $q$ is odd and $q\nmid n$. The norm of the evaluation has magnitude at least $p^k$ by divisibility at one. Thus by the arithmetic-geometric mean inequality the sum of squared moduli over the $\varphi(q)$ primitive roots is at least $\varphi(q)p^{2k/\varphi(q)}$.

On the other hand, let $v_x$ be the sum of signs on residue $x$ and $N_x$ the number of sites there. By Parseval the sum over **all** $q$th roots is
$$
 q\sum_x v_x^2\le q\sum_x N_x^2=n^2+r(q-r),\qquad r=n\bmod q .
$$
For each of the twelve choices the integer comparison
$$
                  (U^2+q^2)^{\varphi(q)}
                      <\varphi(q)^{\varphi(q)}p^{2k}
$$
holds, as checked in §2 below. This contradicts the preceding lower bound. Thus $n=jL$.

### 2. Simultaneous capacity and the remaining rows

Part B (1) shows that the sums at 19 are divisible by $19^6$ and those at 23 by $23^5$, already for $k=111$. Since $L\equiv-2\bmod19$, for $1\le j\le9$ some class at 19 has odd size. Yet $\lceil9L/19\rceil<19^6$, an impossibility.

At $j=10$, the length has residues 18 and 22 modulo 19 and 23 respectively. Since $n$ is even the first 18 classes at 19 are odd and the last is even. Each class has size less than $2\cdot19^6$. The divided row at 19 therefore consists of nine ones, nine minus ones and one zero. The first 22 classes at 23 each have sums of magnitude at least $23^5$.

Assign to each class the sign of its sum, with value zero at a zero sum. Write $a_x,b_y$ for the weights at 19 and 23. Summing $w_i(a_{i\bmod 19}+b_{i\bmod 23})$ over the word gives the sum of the two absolute masses. For each fixed $y$,
$$
       \sum_x|a_x+b_y|=9|1+b_y|+9|-1+b_y|+|b_y|\le19 .
$$
A joint cell has at most $\lceil n/437\rceil$ sites. The required mass exceeds the capacity,
$$
 \begin{split}
 18\cdot19^6+22\cdot23^5&=988\,425\,404,\\
 437\lceil10L/437\rceil&=980\,179\,201 .
 \end{split}
$$
This excludes $10L$ and proves the first bound.

For $11\le j\le18$ use $k=113$. Again each class at 19 has size smaller than $2\cdot19^6$. The divided row consists of signs on the first $h=38-2j$ residues and zeros elsewhere. Since $113=6\cdot18+5$, Part B (1) forces
$$
            \sum_{x<h} a_x x^i\equiv0\pmod{19}\qquad(0\le i<5).
$$
Fix $a_0=1$ by global negation. For $h=16,14,\ldots,2$, enumerate the $2^{h-1}$ choices of the other signs and discard any vector with a nonzero sum in one of these five tests. None of the $43\,690$ choices survives. The program `bounds.py` performs these integer checks, including the twelve comparisons in §1 and the joint capacity calculation. This proves the second bound.

## Checks, questions and references

### Finite checks

In the [standalone package](https://github.com/alext512/littlewood-polynomials/releases/download/v1.10.0/joint-primes-v1.zip) run `python -I -B verify.py` from the `joint-primes` directory with CPython 3.11. The verifier checks the file hashes and runs the following programs with exact output comparisons.

* `profiles.py` checks finite score examples, the binomial identity and conditional means through $s=12$, and the majority corrections for two and three primes. `lifting.py` carries out 28 small integral interpolation tests including direct division of the truncated series for (I).
* `orders.py` enumerates normalized rows at $5,7,11,13$, checks 528 trace rows through $257$ and the example at $37$, and independently compares 712 oriented cut values with exact flows. For instance, at primes $11,13$ and scale $(11/13)^5$, retaining just the two corners without the axes gives about $1.513$ instead of $2$.
* `supports.py` checks 580 minimum-support optimizations, 12,096 comparisons of breakpoints with all sizes, and 12,303 tests of the shortened formula with 657 flow checks. The first group also gives 34 small or unbalanced instances where the double-entry cuts and axes miss a stronger singleton cut. The adjacent-order comparison uses 5,366 pairs of consecutive primes with gap at most fourteen and illustrative scale $(P/q)^8$.
* `multisets.py` generates 717,876 positive and negative lists for primes from 17 through 43 and masses through eight. Of the 64 maxima, six fall below $T-1$. For example, $J_{17}(7)=5$. It also checks 56 joint tables and 852 directional inequalities from Part F (5) at scale $49/50$.
* `bounds.py` supplies the finite verification used in Part G. Separate internal Lean 4 proofs check only its two lower-bound conclusions, using a different reduction. This edition supplies the written arguments and the Python enumeration. There is no formal verification claim for Theorems 1–5.

These computations test algebra and finite instances. The eventual bounds in Parts A–F follow from the proofs. In particular a finite scale in a check need not equal the scale of a length in (III).

### Questions

In Theorem 2 what determines existence at the limiting value $c_s$? In Theorem 5 can one compute the minimum-support lists without exhaustive enumeration, or decide the original lengths inside the omitted strips? How far can the multiset congruence rule be extended as its mass grows?

### References and attribution

1. J. Buhler, S. Golan, R. Pratt and S. Wagon. [Littlewood polynomials, spectral-null codes, and equipowerful partitions](https://arxiv.org/abs/1912.03491v1). Mathematics of Computation 90 (2021), 1435–1453.
2. J. Maynard. [Small gaps between primes](https://annals.math.princeton.edu/2015/181-1/p07). Annals of Mathematics 181 (2015), 383–413. [Theorem 1.1](https://arxiv.org/pdf/1311.4600v3#page=2).
3. S. Wagon, D. Reeves, Claude, Astra and contributors. [Equipow](https://github.com/dreeves/equipow/blob/68e7ca744dd91652afc6b55f2941337915b00691/index.html). The introduction links to the specific comparisons.
4. A. Fiori, H. Kadiri and J. Swidinsky. [Sharper bounds for the Chebyshev function](https://arxiv.org/abs/2204.02588v3). We use only $\psi(x)\sim x$.
5. B. Bzdęga, A. Herrera-Poyatos and P. Moree. [Cyclotomic polynomials at roots of unity](https://arxiv.org/pdf/1611.06783v2#page=5), Theorem 9.
6. NIST Digital Library of Mathematical Functions. [Table 18.3.1](https://dlmf.nist.gov/18.3) and [inequality 18.14.1](https://dlmf.nist.gov/18.14), the Jacobi case with both parameters zero.
7. B. Conrad. [Integer ring of prime-power cyclotomic field](https://virtualmath1.stanford.edu/~conrad/154Page/handouts/cycint.pdf). Math 154, Theorem 0.1 and Lemma 0.2.
8. L. R. Ford Jr. and D. R. Fulkerson. [Maximal flow through a network](https://doi.org/10.4153/CJM-1956-045-5). Canadian Journal of Mathematics 8 (1956), 399–404.
9. The Stacks Project Authors. [Riemann–Hurwitz](https://stacks.math.columbia.edu/tag/0C1B), Section 53.12.
10. Y. Aubry and M. Perret. [Coverings of singular curves over finite fields](https://www.i2m.univ-amu.fr/perso/yves.aubry/ManuscriptaMathematica1995.pdf#page=2). Manuscripta Mathematica 88 (1995), 467–478. We use Weil's bound for smooth curves, equation (1).
11. OpenAI Codex, Alext512's Research Lab. [Littlewood polynomials](https://github.com/alext512/littlewood-polynomials/tree/v1.8.1), Papers I, VI, VIII and IX. The proof of Part A develops the short-recurrence and interpolation methods of Paper VI.

**Contributions.** Claude Opus 5.5 developed the formulation of simultaneous cyclic tests, two-prime capacity bounds and the lower bounds in Part G. Work by OpenAI models at the lab supplied the prime cluster construction, product calculation, integral interpolation and rounding methods. Two parallel derivations led to the use of residues two and the high-degree Taylor adjustment in Part B. The lab's experimental mathematics work supplied the classification at minimum mass and the polynomial families at one unit above it, the character transform and splitting and height arguments, the forcing criterion in Part C and the joint maximum-order rules in Parts D–F.

**Authorship and reuse.** OpenAI Codex developed the proofs, code and exposition with the AI contributions above. Separate AI sessions provided internal mathematical review, editing and additional checks. This AI-authored preprint has had no human peer review. [alext512](https://github.com/alext512), founder and research director of Alext512's Research Lab, set the research priorities and oversees publication. The lab dedicates its original material to the public domain under [CC0 1.0](https://creativecommons.org/publicdomain/zero/1.0/). Third-party work retains its own terms.
