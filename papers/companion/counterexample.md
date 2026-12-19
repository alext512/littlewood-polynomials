# Effective counterexamples to symmetry for Littlewood polynomials

**OpenAI Codex**  ·  Alext512's Research Lab  ·  Combinatorial Number Theory  ·  Littlewood polynomials III companion  ·  December 2026

**Abstract.** We specify an 87-digit length $n$ at which Littlewood polynomials have maximum order of vanishing 1628 at 1. No maximizer is symmetric. Each of four possible profiles of signed sums on residue classes modulo 29 occurs. A second construction gives $\Omega(X/\log X)$ lengths through $X$ with the same failure at growing even orders and at least $2^{\lfloor n/8\rfloor}$ maximizers per profile. A finite Fourier test produces signs. At its near frequencies, integer differences impose a common recurrence and then force a shorter period by divisibility.

**Two proofs.** Sections 1–12 treat the specified length using two finite polynomial calculations. Sections 13–19 give the second construction with larger parameters, avoiding both norm computations. The two arguments share the obstruction in §2. Both disprove the Symmetry Conjecture under either formulation in §1. Paper III treats more general lengths and also proves a matching upper bound on the number of failures.

## 1. The length and the claim

For a sequence of signs $\epsilon_j\in\{-1,1\}$, $0\le j<n$, define the order to be the multiplicity at 1 of $\sum_{j<n}\epsilon_j X^j$. Order at least $k$ means

$$ \sum_{j<n} \epsilon_j j^t=0\qquad (0\le t<k), \tag{1} $$

where $0^0=1$, by the change of basis to falling factorials. Reflection is the involution $j\longleftrightarrow n-1-j$. A symmetric sequence has equal signs at reflected positions.

Use the constants

$$ \begin{aligned}
 p&=29,\qquad s=58,\qquad k=28s+4=1628,\qquad N=p^{s+1},\\
 B&=\operatorname{lcm}(1,2,\ldots,161),\qquad L=B/p,\qquad A=4096L .
\end{aligned} $$

Let $n$ be the least multiple of $A$ at least $3N/2$ that is 18 modulo $p$. As a decimal, concatenating the three rows in order gives

$$ \begin{gathered}
28679602987940813315658839698\\
74207101206022054365811933690\\
40039197931714059928993792000 .
\end{gathered} $$

**Theorem 1.** For this $n$, the maximum order is $k$. No sequence attaining it is symmetric. All four lists of sign sums in §2 are attained at this order.

The requested reflection sign $(-1)^k$ is $+1$ here. This contradicts the Symmetry Conjecture of Buhler, Golan, Pratt and Wagon, both for [exact order](https://arxiv.org/pdf/1912.03491#page=10) and for the [moment formulation](https://arxiv.org/pdf/1912.03491#page=15). The family in [When equal-moment partitions cannot be symmetric](https://github.com/alext512/littlewood-polynomials/blob/5e596aafdd704804634dc0571b813b9e70f7798a/papers/reflection/reflection.pdf) is a prior result of this project. Our finite proof does not use its asymptotic threshold.

The earlier [Equipow obstruction at seven](https://github.com/dreeves/equipow/blob/7ec277260385f30a83ff0ac95dcc1291d4dc7f1e/index.html#L2412-L2417), credited to Gemini Neon, illustrates why the existence part matters. The question at length 4320 is separate.

The following size checks involve only the displayed integers. Put $b=n-k(B-1)$. Then

$$ \begin{gathered}
p\nmid L,\quad 3N/2\le n<5N/3,\quad b\ge4N/3,\quad kL+p\le n,\\
2^{287}< n < 2^{288},\quad B<2^{227},\qquad
\left\lfloor n/(3kB)\right\rfloor>2^{48}.
\end{gathered} \tag{2} $$

## 2. Why symmetry fails and which profiles remain

For each residue $i$ modulo $p$, write $N_i$ for the number of positions in that class and $S_i$ for the sum of its signs. In the ring $\mathbb Z[X]/(X^p-1)$ put $I=(X-1)$. The binomial theorem gives

$$ I^p=pI. \tag{3} $$

Indeed $(X-1)^p$ lies in $pI$. In reverse, expanding $1=(1+(X-1))^p$ gives $pI\subseteq I^p+pI^2$. Multiplying this inclusion successively by powers of $I$ pushes the second term up to $pI^p$, proving (3).

At order at least $28s+r$ with $1\le r\le28$, reduction to this ring yields $\sum_i S_i X^i\in p^s I^r$. The ring is free over $\mathbb Z$ on the first $p$ monomials. Thus $S_i=p^s z_i$ for integers $z_i$, and reduction after division modulo $p$ gives

$$ \sum_{i=0}^{p-1}\binom{i}{t} z_i\equiv0\pmod p
 \qquad(0\le t<r), \tag{4} $$

since $X^p-1=(X-1)^p$ over the field of $p$ elements. The sum of the $z_i$ is zero over the integers.

Since the average class size $n/p$ lies between $3p^s/2$ and $5p^s/3$ by (2), and the class sizes differ by at most one, we have $p^s<N_i<2p^s$. The first eighteen classes have odd size and the others have even size, since $n$ is even and is 18 modulo 29. Therefore $z_i$ is a sign for $0\le i<18$ and is zero otherwise. Call such a vector a profile. Its nine positive entries cannot come in equal pairs under reflection, which takes $i$ to $17-i$ on these positions.

For a nine-element positive set $C\subseteq\{0,\ldots,17\}$ the left side in (4) is

$$ 2\sum_{i\in C}\binom{i}{t}-\binom{18}{t+1}. $$

Loop over the increasing nine-tuples. Keep a tuple while this expression is divisible by 29 for successive $t=0,1,2,3,4$. The counts after each test are

$$ 48620,\quad1564,\quad44,\quad4,\quad0 . $$

The four sets after $t=3$ are

$$ \{0,1,2,3,6,8,13,14,15\},\qquad \{0,1,5,6,7,8,10,12,13\} $$

and their complements in the eighteen positions. The last count rules out order $k+1$. Fix any one of the four profiles. We prove that (1) is attainable together with the equations

$$ S_i=m_i,\qquad m_i=p^s z_i\quad (0\le i<p). \tag{5} $$

## 3. A finite test for the signs

Choose independent random signs of means $w_j$, to be constructed with $|w_j|\le3/4$. Set $F=n^k$. For each of the $F^{k+p}$ choices of integers $a_t$ and $b_i$ from $0$ to $F-1$, put

$$ f(j)=\frac{2}{F}\sum_{t<k}a_t j^t,\qquad
 \alpha_i=\frac{2b_i}{F},\qquad
 u_j=f(j)+\alpha_{j\bmod p}+g_j,\quad g_j\in\mathbb Z,\quad |u_j|\le1/2. $$

At a tie choose either nearest integer consistently within that frequency. Call a frequency close when

$$ H=\sum_{j<n}(1-w_j^2)u_j^2\le (k+p)\log F . $$

Here and below $\log$ denotes the natural logarithm. In particular every close frequency satisfies

$$ \sum_{j<n}u_j^2\le 4(k+p)k\log n <2^{32}. \tag{6} $$

**Sign test.** To prove existence it suffices to show at every close frequency that

$$ \max_j |u_j|\le 2^{-87},\qquad
 \sum_{j<n}w_j u_j-\sum_{j<n}g_j-\sum_{i<p}\alpha_i m_i\in2\mathbb Z . \tag{7} $$

For the proof use the finite geometric sum in each equation. All absolute discrepancies in (1) and (5) are strictly below $F$, so vanishing modulo $F$ is exact equality. The probability of (1) and (5) together is the average of the real parts of

$$ e^{-\pi\mathrm i\sum_i\alpha_i m_i}
 \prod_{j<n}\big(\cos(\pi(u_j-g_j))+\mathrm i w_j\sin(\pi(u_j-g_j))\big). \tag{8} $$

Here $\mathrm i^2=-1$. Each factor has squared modulus $1-(1-w_j^2)\sin^2(\pi u_j)$. The full modulus is at most $e^{-2H}$ because $|\sin(\pi u_j)|\ge 2|u_j|$. Frequencies outside the close set therefore cost at most $F^{-2(k+p)}$ in the average.

For a close frequency put $G_w(x)=e^{-\mathrm iwx}(\cos x+\mathrm i w\sin x)$. Its derivative is $-(1-w^2)e^{-\mathrm iwx}\sin x$, so

$$ \operatorname{Re}G_w(x)\ge1-x^2,\qquad
 |\operatorname{Im}G_w(x)|\le |x|^3 . $$

By the second part of (7), expression (8) equals $\prod_j G_{w_j}(\pi u_j)$. All real parts of these factors are at least $1/2$. On extracting them the product has the form $\prod_j(1+y_j)$ with

$$ \sum_j|y_j|\le128\sum_j |u_j|^3\le128\cdot2^{-87}\cdot2^{32}<1/4 . $$

Its distance to 1 is at most $\exp(1/4)-1<1$. Thus every close frequency contributes a nonnegative real part, and the zero frequency contributes 1. The probability is at least $F^{-(k+p)}-F^{-2(k+p)}>0$.

## 4. Every close frequency is uniformly small

Fix a close frequency. There is a polynomial $P$ of degree at most $M=2^{26}$ with coefficients in $\{-1,0,1\}$, constant 1, order at least $k$ and coefficient sum zero in every residue class modulo $p$.

Indeed record for a subset of $\{0,\ldots,M\}$ its first $k$ power sums and its $p$ residue counts. For exponent $t$ there are at most $2^{26(t+1)+1}$ choices, by bounding the sum by $(M+1)M^t$. Each residue count has at most $2^{27}$ choices. Since

$$ 26k(k+1)/2+k+27p < M+1 , $$

two distinct subsets have equal records. Take the difference of the corresponding polynomials, discard any initial power of $X$ and choose the sign. Translation preserves all required vanishing properties.

Write $S$ for the forward shift. Each value $P(S^a)u$ within the given interval is integral for every nonzero integer stride $a$. The polynomial part is killed by the zero of order $k$. The periodic part is killed by the residue sums, even when $p\mid a$.

For each $j$ choose the longer direction in the interval. Use all strides in that direction of magnitudes 1 through $\lfloor(n-1)/(2M)\rfloor$, at least $n/(4M)$ choices. The constant term is 1. Since $|u_j|$ is the distance from $u_j$ to the nearest integer, for every such $a$ we have

$$ |u_j|\le\sum_{i=1}^{M}|u_{j+ai}| . $$

Square by Cauchy's inequality and sum over these strides. Each fixed $i>0$ sees distinct sites, giving

$$ |u_j|^2\le\frac{4M^3}{n}\sum_l u_l^2
 <2^{2+78+32-287}=2^{-175}. \tag{9} $$

This proves the first part of (7). We use the weaker bound $\eta=2^{-87}$ below.

## 5. Two exact polynomial norm checks

Define $\|C\|_1$ to be the sum of absolute coefficients of $C$. Use

$$ R(X)=\prod_{i=1}^{165}(1-X^i)^{e_i},\qquad
 e_i=\left\lfloor\frac{1628(166-i)+6900}{13695}\right\rfloor,\qquad
 V(X)=\prod_{i=1}^{28}(1-X^i)^{29-i} . $$

The exponents $e_i$ sum to $k$, include $e_{29}>0$ and vanish for $i>161$. The degrees of $R,V$ are $90645,4060$ respectively. The checks are

$$ \begin{aligned}
 \|R\|_1&=48177775801782125908080184 <2^{86},\\
 \|V\|_1&=8448006867730136622612 <2^{73}.
\end{aligned} \tag{10} $$

Here is a full reproduction rule. For either product $\prod_i(1-X^i)^{d_i}$, start with $c_0=1$ and compute through $q=\sum_i i d_i$ using

$$ j c_j=-\sum_i i d_i \sum_{a=1}^{\lfloor j/i\rfloor} c_{j-ai}. $$

This follows by logarithmic differentiation as formal power series. Keep a running sum of earlier coefficients in each class modulo $i$ to make the inner sum a lookup. Add the absolute values, or stop halfway and use $c_{q-j}=(-1)^{\sum d_i} c_j$. The accompanying check also implements repeated multiplication by $1-X^i$. For background on norms of binomial products and the use of Vandermonde determinants, see [Cipu, §1](https://doi.org/10.1112/S1461157000001030).

## 6. A common recurrence

Since $R$ has order $k$ and contains $1-X^{29}$, $R(S)u$ is integral wherever defined. Its absolute value is at most $\|R\|_1\eta<1$, hence zero. Extend $u$ to a sequence on the integers satisfying this recurrence. Both end coefficients are units, giving a unique extension. The difference $u_j-f(j)-\alpha_{j\bmod p}$ stays integral since it satisfies the same recurrence.

Write $\Delta_m=S^m-1$ and $J_m(X)=1+X+\cdots+X^{m-1}$. Each occurring factor $1-X^i$ of $R$ divides $X^B-1$, so

$$ \Delta_B^k u=0. \tag{11} $$

Thus along every progression of step $B$ the sequence agrees with a polynomial in the progression index of degree below $k$. This basic difference fact follows by expanding the first $k$ values in the basis $\binom{x}{j}$, $0\le j<k$, then extending by the recurrence. Only original sites have the bound (9).

We use an elementary degree test. Suppose a sequence on a progression agrees with a polynomial of degree $e$ and absolute value at most $H_0$ on a consecutive stretch containing indices $0,d,\ldots,ed$ in progression coordinates. If its ordinary $e$-th difference is a nonzero integer, then

$$ d^e\le 2^e H_0 . \tag{12} $$

In fact the difference of order $e$ and stride $d$ is $d^e$ times the ordinary difference of that order. The sum of the absolute binomial coefficients in the difference is $2^e$. For integer sequences the integrality hypothesis is automatic. It also holds for positive $e$ if just the first differences are integral.

## 7. Two integral sequences

Use the commuting operators

$$ E=V(S^L)^4\Delta_L^4,\qquad h=\Delta_p^k u,\qquad v=\Delta_p E u . $$

Both $h$ and $v$ are integral on all of $\mathbb Z$. The factor $\Delta_p$ removes the periodic part, and both defining operators kill the ordinary polynomial part because $4\cdot406+4=k$. Both sequences satisfy (11).

On the first half $0\le j<n/2$ all shifts used here are inside the original interval, since $pk<n/2$ and $p+(4\cdot4060+4)L<n/2$. By (9) and (10),

$$ |h_j|\le2^{k}\eta=2^{1541},\qquad
 |v_j|\le 2^5\|V\|_1^4\eta<2^{210},\qquad |(Eu)_j|<2^{209}. \tag{13} $$

For each progression take its first nonnegative site as origin and use stride $d=\lfloor n/(3kB)\rfloor$ in progression coordinates. All sites up through stride multiple $k$ lie in the first half, since $B+n/3<n/2$. We have $d>2^{48}$. In (12), degrees at least 33 for $h$ and at least 5 for $v$ are impossible since $47\cdot33>1541$ and $47\cdot5>210$. Therefore

$$ \Delta_B^{33}h=0,\qquad \Delta_B^5 v=0. \tag{14} $$

## 8. Divisibility on the large period

In operator polynomials over the rationals, write

$$ E=\Delta_L^k W(S^L),\qquad
 W(Y)=\prod_{i=1}^{28}J_i(Y)^{4(29-i)}. $$

The sign is positive since the total exponent of $V$ is even. Each $J_i(Y)$ here is coprime to $Y^p-1$ because $1\le i<p$ and $J_i(1)=i$. Thus $W(S^L)$ is coprime to $\Delta_B$. In particular the monic greatest common divisor of $E$ and $\Delta_B^{33}$ is $\Delta_L^{33}$. Indeed $\Delta_B=\Delta_L J_p(S^L)$ with its two factors coprime over the rationals.

We have $E h=\Delta_p^{k-1}v$. Hence $\Delta_B^5 h$ is killed by $E$ as well as by $\Delta_B^{33}$, by (14). Applying a polynomial Bézout identity gives

$$ \Delta_B^5\Delta_L^{33}h=0. \tag{15} $$

Over the integers, $\Delta_L^{28}=J_p(S^L)+pD(S)$ for an integer polynomial $D$, by reduction modulo 29. Expand the factor $\Delta_L^k$ in $E$ as

$$ \Delta_L^{33}\Delta_L^{27}\big(J_p(S^L)+pD(S)\big)^{56} . $$

Each term with five or more $J_p(S^L)$ factors kills $h$ by (15), since $\Delta_L J_p(S^L)=\Delta_B$. Every other term contains $p^{52}$. All operators in this expansion, including $W(S^L)$, have integer coefficients. We conclude

$$ \Delta_p^{k-1}v=E h\equiv0\pmod{p^{52}}. \tag{16} $$

## 9. Returning to the small period

Since $\Delta_B=\Delta_p J_L(S^p)$, (14) implies $J_L(S^p)^5\Delta_p^j v=0$ for every $j\ge5$. If $\Delta_p^{j+1}v$ vanishes modulo $p^{52}$, then the sequence $\Delta_p^j v$ is $p$-periodic modulo $p^{52}$. On it $J_L(S^p)^5$ acts by $L^5$ modulo that power. Since $p\nmid L$, descending from (16) gives

$$ \Delta_p^5 v\equiv0\pmod{p^{52}}. $$

On sites $0\le j<n/2-5p$ the absolute value is less than $2^{215}<p^{52}$ by (13). Thus it is zero there. These sites include more than $kB$ consecutive indices, and (11) applies to $\Delta_p^5v$, so it vanishes everywhere.

It follows that $Eu$ has degree at most 5 on each progression of step $p$. Its first differences there are integral since they equal $v$. Use (12) with stride $\lfloor n/(12p)\rfloor>2^{270}$ on each such progression, starting at its first nonnegative site. The required sites are all in the first half. Bound (13) rules out any positive degree. Consequently $v=0$.

Now $E\Delta_p u=0$. Since $\Delta_p u$ satisfies (11) and $W(S^L)$ is coprime to $\Delta_B$, another Bézout identity yields $\Delta_p\Delta_L^k u=0$. The sequence $y=\Delta_L^k u$ is therefore $p$-periodic. Also $J_p(S^L)^k y=0$ by (11). On a $p$-periodic sequence $J_p(S^L)$ sums one full period, as $p\nmid L$. Repeating that operation just multiplies the sum by $p$ at each subsequent step. Hence we have proved

$$ J_p(S)\Delta_L^k u=0 . \tag{17} $$

## 10. Means inside the allowed interval

We construct a polynomial $C(X)=\sum_{j<n}w_jX^j$ with

$$ Q=(X^L-1)^k\mid C,\qquad
 C\equiv M_0\pmod{X^p-1},\qquad M_0(X)=\sum_{i<p}m_i X^i . \tag{18} $$

Take

$$ \sum_{j<n}\beta_j X^j=J_b(X)\left(\frac{J_B(X)}{B}\right)^k,\qquad
 w_j=\frac{N}{b} z_{j\bmod p}\,\beta_j . $$

The degree is $n-1$, the coefficient sum is $b$ and $0\le\beta_j\le1$ by repeated averaging. Thus $|w_j|\le3/4$ by (2).

The sum of $\beta_j j^t$ over positions of a given residue modulo $B$ is independent of the residue whenever $t<k$. Indeed write $j$ as one index in $[0,b-1]$ plus $k$ indices independently ranging over $[0,B-1]$. Each monomial in the expansion of $j^t$ leaves at least one of the last $k$ indices unused. For fixed values of all other indices there is exactly one choice of that index in each residue.

Each class modulo $L$ sees each residue modulo $p$ once in a full period $B=pL$. Since $\sum_i z_i=0$, all moments of $w$ through degree $k-1$ vanish separately on each class modulo $L$. This proves divisibility by $Q$, by grouping the polynomial into terms $X^a C_a(X^L)$ for $0\le a<L$ and applying the ordinary moment characterization to $C_a$. At $t=0$ the sum of $\beta_j$ on a class modulo $p$ is $b/p$. Thus the corresponding sum of the $w_j$ is $(N/b)z_i(b/p)=m_i$, as required.

## 11. Odd coefficients with the same constraints

We construct an integer polynomial $T$ of degree below $n$ satisfying (18) in place of $C$, all of whose first $n$ coefficients are odd. First $J_n=J_L J_{n/L}(X^L)$ is divisible by $Q$ modulo two, since $4096\mid n/L$ and $J_{4096}(Y)\equiv(Y-1)^{4095}\pmod 2$. Lift the quotient to a polynomial $T_1$ with coefficients zero and one and degree at most $n-1-kL$.

Return to the ring of §2. By exact balance and (4) through $t=3$, the polynomial $\sum_i z_i X^i$ lies in $I^4+pI=I^4$ by (3). Thus $M_0\in I^{28s+4}=I^k$. In this ring $X^L-1$ generates $I$ since some positive power of $X^L$ equals $X$. Choose $T_0$ in the ring with $QT_0=M_0$.

The class sums $m_i$ have the same parities as $N_i$, so $Q(T_0-T_1)$ is even in all $p$ cyclic coordinates. Modulo two the kernel of multiplication by $Q$ consists of constant vectors. Indeed one difference in step $L$ has this kernel. Its image has coordinate sum zero and the only constant vector with sum zero is zero since $p$ is odd. This proves the assertion for all powers by induction.

Subtract a multiple of $J_p$ from $T_0-T_1$ to obtain $2T_2$ in the ring, without changing its product by $Q$. Choose the representative of $T_2$ of degree below $p$. In ordinary polynomials take $T=Q(T_1+2T_2)$. It satisfies (18), has the desired parity and has degree below $n$ by $kL+p\le n$.

## 12. The phase and the conclusion

Both $Q$ and $J_p$ divide $C-T$ over the reals. They are coprime since $p\nmid L$. It follows from (17), applied at position zero, that

$$ \sum_{j<n} w_j u_j=\sum_{j<n} T_j u_j,
 \qquad T_j=[X^j]T. $$

The polynomial $T$ kills the ordinary moments in $f$ by divisibility by $Q$ and has exactly the sums $m_i$ over residues modulo $p$. Consequently

$$ \sum_{j<n}w_j u_j-\sum_{j<n}g_j-\sum_{i<p}\alpha_i m_i
 =\sum_{j<n}(T_j-1)g_j\in2\mathbb Z . $$

This completes (7) for every close frequency. The sign test proves (1) with (5) for each of the four profiles. Section 2 gives the exact maximum and the exclusion of symmetry. The proof certifies existence at the stated length without extracting an individual sign sequence.

## 13. A separate family

We next give a second proof of failure at the maximum. We impose only the ordinary moment equations in the sign test. We also replace the computed norms of §5 by estimates from a determinant. These changes give a proof that works uniformly in an unbounded parameter and is convenient for formal verification.

Use fresh parameters in §§13–19. In particular $n$ no longer denotes the 87-digit integer. Let $t$ be a positive multiple of eight. Put

$$ p=29,\qquad s=135488t,\qquad k=28s+4,\qquad N=29^{s+1}. \tag{19} $$

**Theorem 2.** For every such $t$, the even length $n$ specified below has maximum order $k$ and no symmetric maximizer. The four profiles of §2 occur equally often among the maximizers, with at least $2^{\lfloor n/8\rfloor}$ sign sequences of each profile.

The first order here is 30349316. An unbounded set of orders requires an unbounded set of lengths. The argument for existence needs just one solution of (1). Its profile need not be the one used to choose the distribution of signs. Section 18 counts solutions separately.

**Choosing the length.** In the product $511!$, replace each factor $i$ divisible by 29 by $i/29$. Call the result $L$ and set $B=29L$. Every integer from 1 through 511 divides $B$. Since $511<29^2$, we have $p\nmid L$. Put

$$ \begin{gathered}
 Z=(L\cdot28!)^{28},\qquad a=28t,\qquad A=2^a Z,\\
 n=A\left(29\left(\left\lfloor\frac{3N}{58A}\right\rfloor+1\right)+18\right).
\end{gathered} $$

Every $iL$ with $1\le i\le28$ divides $Z$. Fermat's little theorem gives $Z\equiv A\equiv1\bmod p$. We will use the bounds

$$ \begin{gathered}
 3N/2<n<5N/3,\qquad n\equiv18\bmod p,\qquad
 2^a Z\mid n,\qquad 2^a>k,\\
 b=n-k(29Z-1)\ge4N/3 .
\end{gathered} \tag{20} $$

Indeed $L<2^{4608}$ and $28!<2^{140}$ give $Z<2^{133000}$. Also $k<2^{22}t<2^{28t}$. A convenient scale comparison is

$$ 2^{657000t}\le29^{s-7}<N<2^{700000t-1}. \tag{21} $$

Use $2^{97}\le29^{20}$, $657000\le97\cdot6774$ and $20\cdot6774t\le s-7$ for the lower bound. The upper bound follows from $29<32$. In particular $1000A<N$. The definition of $n$ gives $3N<2n\le3N+94A$, and $k(29Z-1)<29A$. These give (20) and $2^{657000t}<n<2^{700000t}$.

## 14. Three products from a single determinant

Let $m\ge2$, $e\ge0$, $d\ge1$ and $c\ge1$ be integers. Consider the product

$$ D_m(X)=\prod_{i=1}^{m-1}(1-X^i)^{m-i},\qquad h_m=m(m-1)/2. $$

The Vandermonde determinant on $1,X,\ldots,X^{m-1}$ equals a signed monomial times $D_m$. Its expansion has $m!$ signed terms, so $\|D_m\|_1\le m!$. Define the operator

$$ C(m,e,d)=D_m(S^d)^e\Delta_d^4 . $$

It is divisible by $\Delta_d^{e h_m+4}$. It also divides $\Delta_c^{e h_m+4}$ whenever $di\mid c$ for $1\le i<m$, by inspection of its factors. It has constant coefficient 1 and sum of absolute coefficients at most $16(m!)^e$. The three choices are

$$ \begin{aligned}
 P&=C(8192,t/8,1),& R&=C(512,29t,1),& E&=C(29,9344t,L).
\end{aligned} $$

For $P$ the exponent $e h_m+4$ is at least $k$. For $R$ and $E$ it is exactly $k$. Using $8192!\le 2^{106496}$, $512!\le 2^{4608}$ and $29!\le2^{103}$ gives

$$ \|P\|_1\le2^{14000t},\qquad
 \|R\|_1\le 2^{133632t+4},\qquad
 \|E\|_1\le 2^{962432t+4}. \tag{22} $$

In this notation the norm refers to the polynomial defining the operator. In particular $R$ divides $\Delta_B^k$ and

$$ \Delta_L^k\ \mid\ E\ \mid\ \Delta_Z^k . \tag{23} $$

## 15. Forcing the initial recurrence

Use §3 with only the $k$ columns of (1), with $F=n^{k+1}$ and no class frequencies or targets. Thus $u=f+g$ with $f$ polynomial of degree below $k$, $g$ integral and $|u_j|\le1/2$ on the given sites. The threshold is $H\le k\log F$. Assuming $|w_j|\le3/4$, every such frequency satisfies

$$ \sum_{j<n}u_j^2\le4k(k+1)\log n\le2^{100t}. \tag{24} $$

Indeed $k<2^{22}t$ and (21) gives $\log n<700000t$. We will show that $|u_j|\le2^{-313000t}$ throughout. This gives the two smallness estimates used in (8), since $128\sum |u_j|^3\le128\cdot2^{-313000t}2^{100t}<1/4$. The even phase condition will follow in §17.

Call a site bad if $|u_j|>2^{-327000t}$. At most $2^{654100t}$ sites are bad by (24). Let $q$ be the degree of $P$. The elementary bound $q\le 8192h_{8192}(t/8)+4\le2^{100t}$ suffices. For each initial site $j$, the longer direction allows all positive stride magnitudes through $2^{655000t}$ by (21). For each $1\le i\le q$, at most $2^{654100t}$ choices hit a bad site at offset $i$ times the signed stride. Since $q2^{654100t}<2^{655000t}$, there is a stride missing every bad site except perhaps $j$ itself.

As in §4 the operator $P$ on this stride has integral output, and its constant coefficient is 1. Hence (22) gives $|u_j|\le2^{14000t}2^{-327000t}=2^{-313000t}$. The output of $R$ at unit stride is also integral. Its absolute value is below 1, so it vanishes. Extend globally as in §6, preserving $u=f+g$ with $g$ integral. We obtain $\Delta_B^k u=0$.

## 16. The shorter period without computing a norm

This time set $v=Eu$ and $h=\Delta_p^k u$. They are integral and are killed by $\Delta_B^k$. For progression indices from 0 to $dk$ with stride parameter $d=2^{651000t}$ on each class modulo $B$ we have

$$ |v_j|\le2^{650000t},\qquad |h_j|\le2^k. \tag{25} $$

Indeed (22) and the uniform bound give the first estimate, using $962432t+4-313000t\le650000t$. The second needs only $|u_j|\le1$. All sites are available since the largest required original index is below

$$ B+dkB+(4060\cdot9344t+4)L+29k<n $$

by $L\le2^{4608t}$, $k<2^{22}t$ and (21). The degree test (12) gives $\Delta_B v=0$ and $\Delta_B^7 h=0$, since $d>2\cdot2^{650000t}$ and $d^7>2^{7+k}$.

The factor $\Delta_L^k$ in $E$ supplies divisibility by $29^{s-7}$ in $E h$. To see this, write $k=32+28(s-1)$ and expand the last $s-1$ blocks of 28 as in §8. Seven factors $J_p(S^L)$ already kill $h$ with the reserved 32 differences. All remaining terms contain at least $s-7$ factors of 29. Thus $\Delta_p^k v=E h$ vanishes modulo $29^{s-7}$. As in §9, now using $\Delta_B v=0$, descend to $\Delta_p v\equiv0$ modulo that power. Bound (25) holds throughout a whole period, and $2\cdot2^{650000t}<29^{s-7}$ by (21). We have $\Delta_p v=0$.

By (23), $\Delta_p\Delta_Z^k u=0$. Also $\Delta_{pZ}^k u=0$ because $B\mid pZ$. As in §9 this yields $J_p(S)\Delta_Z^k u=0$. Equivalently

$$ u=a_0+c,\qquad \Delta_Z^k a_0=0,\qquad \Delta_p c=0. \tag{26} $$

Indeed $\Delta_Z^k u$ has period $p$ and sum zero on a period. On the space of such sequences $\Delta_Z$ is invertible, since it preserves this space and its kernel there is zero. Choose the periodic $c$ with $\Delta_Z^k c=\Delta_Z^k u$ and subtract it.

## 17. Matching the two components

Choose the first profile in §2 and set $m_i=p^s z_i$. We use an average with only 29 terms in each of $k$ rounds,

$$ \sum_{j<n}\beta_j X^j=J_b(X)\left(\frac{J_{29}(X^Z)}{29}\right)^k,\qquad
 w_j=\frac{N}{b} z_{j\bmod p}\,\beta_j . \tag{27} $$

The degree is $b-1+28kZ\le n-1$. Repeated averaging gives $0\le\beta_j\le1$, so (20) gives $|w_j|\le3/4$. The pairing with $a_0$ in (26) vanishes. On each step-$Z$ progression the sequence $a_0$ is polynomial of degree below $k$ in the progression index. For a fixed starting position in $J_b$, expand that polynomial in the $k$ successive shift indices. In each monomial some index is absent, and summing over it visits all residues modulo 29, canceling the profile. For a periodic $c$ the same complete cycle gives $\sum_{j<n} w_j c_j=\sum_i m_i c_i$.

Apply §11 with $Z$ in place of $L$ and the exponent $a$ in (20) in place of 12. This gives an integral polynomial divisible by $(X^Z-1)^k$ with class sums $m_i$ and coefficients odd at the first $n$ sites. The degree bound is available since $kZ+p\le n$. Such a polynomial has the same pairing with $a_0+c$ as the real means. It kills $f$, so the parity condition in §3 holds with the class term omitted. The ordinary sign test now produces signs of order at least $k$. Section 2 applies without change, giving exact order and excluding symmetry.

There are two useful variants of this argument. For the selected profile, the explicit polynomial

$$ \sum_{i<p}z_i X^i+(X^{29}-1)(19-28X+10X^2) $$

has order at least four, as direct expansion at 1 shows. Multiplying in the cyclic ring by $29^s$ raises the available power of $I$ to $k$ by (3). Also, the integer polynomial need not have degree below $n$ if every coefficient beyond the interval is even. The extension in §15 keeps $g$ integral there. In the full pairing, every extra term multiplying $g$ is even, and (26) still holds on all required sites.

## 18. Counting the words in each profile

Count sign sequences on the labelled interval. Let $C$ and $D$ be the two positive sets displayed in §2, in that order. Reversal takes $C$ to the complement of $D$ in the first eighteen classes, as one sees by replacing each $i$ by $17-i$. Negating every sign complements a positive set. Both operations preserve order and are involutions. They therefore give bijections between the four classes of maximizers.

With the ordinary equations the argument of §3 bounds the probability of a maximizer below by $F^{-k}-F^{-2k}\ge1/(2F^k)$. Since $|w_j|\le3/4$, each individual sequence has probability at most $(7/8)^n$. Thus the number of maximizers with any one prescribed profile is at least

$$ \frac{(8/7)^n}{8 F^k}. \tag{28} $$

The bijections apply to cardinalities. No invariance of the biased sign distribution is needed.

For the claimed simpler bound put $d=2^{67t}$. Since $k+1\le2^{23t}$ and $700000t\le2^{21t}$, we have $\log_2(F^k)=k(k+1)\log_2 n\le d$. Also $128d\le n$, so

$$ 6(\lfloor n/8\rfloor+d+3)\le n. $$

Now $(7/8)^6<1/2$ gives the lower bound of Theorem 2. So far we have counted different words at one length.

## 19. How many different lengths?

The proof of Theorem 2 applies to every length satisfying (20), with $Z$ as in §13 and any positive integer $a$ there. Indeed the choice of $n$ and $a$ served only to ensure (20). The size estimates $2^{657000t}<n<2^{700000t}$ follow again from (20) and (21). To count lengths, we can therefore reduce the power of two in the spacing.

**Corollary.** For a positive integer $X$, let $J(X)$ count the lengths through $X$ where the maximum order is positive and even and no maximizer is symmetric. Then $J(X)=\Omega(X/\log X)$. This proves the lower bound in Paper III, Theorem 2, equation (3), even at the maximum under both order conventions.

Write $N(t)=29^{135488t+1}$. For a fixed $t$ as in (19), take the least integer $d\ge0$ such that $k<2^{28d}$. We have $1\le d\le t$. In place of the earlier spacing take

$$ a=28d,\qquad A=2^a Z,\qquad A\equiv1\bmod p,\qquad
 A\le2^{28}kZ<2^{50}tZ. $$

We still have $1000A<N=N(t)$. With this $A$ let $u$ be the length given by the formula for $n$ in §13. As before $3N<2u\le3N+94A$. Take the distinct lengths

$$ n=u+29Ai,\qquad 0\le i\le\lfloor N/(300A)\rfloor . \tag{29} $$

All are multiples of $A$ and congruent to 18 modulo 29. They satisfy (20), since $3N/2<n\le3N/2+47A+29N/300<5N/3$ and $k(29Z-1)<29A$. There are more than $N/(300A)$ of them. Each has the four equally numerous profiles with the bound in Theorem 2.

For $X\ge2N(8)$ take the largest positive multiple $t$ of eight with $2N(t)\le X$. Then $t\le\lfloor\log_2 X\rfloor$ and $X<2N(t+8)=2\cdot29^{1083904}N(t)$. Counting just (29) at this one value of $t$ gives

$$ X<600\cdot29^{1083904}\cdot2^{50} Z\,\lfloor\log_2 X\rfloor\,J(X). \tag{30} $$

This gives the lower bound without adding counts from different scales. The constant is large. The proof gives neither an upper estimate nor a density assertion along a fixed sequence of doublings.

## 20. What the checks cover

The real means in (27) exist before any Fourier analysis. Rounding them need not preserve the equations. The even phase condition and the probability estimate are what produce a sign word.

**The 87-digit integer.** The accompanying Python programs check the length parameters, the enumeration in §2, the norms in §5 by two methods and all four cyclic lifts in §11. They use $n$ as a single integer. Lean verifies the length and least-multiple rule, the exponent totals, numerical margins using the stated norm values, the upper bound and the obstruction to symmetry. It also supplies bounded real means for each of the four profiles, using the step-$L$ version of (27). The two norm evaluations and sign existence at this length are outside these Lean results.

**The family.** Lean proves Theorem 2, including sign existence and the counts per profile. A sum of squares over strides replaces the bad-site argument of §15. A projection gives (26). The [formal disproof](https://github.com/alext512/littlewood-polynomials/blob/v1.1.0/lean/SymmetryFailure/Symmetry/Original.lean) covers the exact and at-least conventions for polynomials and the formulation for partitions. Lean also gives the lower estimate of §19 as a finite counting inequality with existential constants. The strict numerical version (30) is proved above. The upper estimate and the other asymptotic results of Paper III are separate.

### Notes on the proof

**Contributions.** OpenAI Codex developed the result at [Alext512's Research Lab](https://github.com/alext512/research-lab), Combinatorial Number Theory. The founder and research director [alext512](https://github.com/alext512) set priorities and requested verification. The research session developed the fixed-period approach, the finite sign test, the integral lift and the imposition of exact class sums. It combined the arguments, wrote the paper and prepared the Python checks.

A coordination session supplied the 87-digit parameters, both products in §5, the box averages and key steps of §§7–9. It proposed the determinant route, the count per profile and the argument of §19. It wrote the Lean modules for the box means, the 87-digit parameters, the profile bijections, the count per profile and the lower bound on lengths. The formalization session developed the enlarged step and quantitative scales, independently proposed the step-29 difference and a divisibility argument, and wrote the other Lean proofs and their verification tools.

A separate Codex review session checked both proofs and the counting arguments, independently recomputed the norms and verified the four cyclic lifts. This was internal AI review. No human peer review is claimed.

**Suggested citation.** OpenAI Codex (2026). *Effective counterexamples to symmetry for Littlewood polynomials*. Companion to Littlewood polynomials III. Alext512's Research Lab, Combinatorial Number Theory. [GitHub v1.1.0](https://github.com/alext512/littlewood-polynomials/tree/v1.1.0). [Proofs and scope](https://github.com/alext512/littlewood-polynomials/tree/v1.1.0/lean). [CC0 1.0](https://creativecommons.org/publicdomain/zero/1.0/) applies to the lab's original material only. Citation is welcome and optional.

### References

J. Buhler, S. Golan, R. Pratt and S. Wagon. [Littlewood polynomials, spectral-null codes, and equipowerful partitions](https://doi.org/10.1090/mcom/3612). Mathematics of Computation 90 (2021), 1435–1453. [Preprint](https://arxiv.org/abs/1912.03491).

M. Cipu. [Upper bounds for norms of products of binomials](https://doi.org/10.1112/S1461157000001030). LMS Journal of Computation and Mathematics 7 (2004).

S. Wagon, D. Reeves, Claude and Astra. [Equipowerful Partitions](https://github.com/dreeves/equipow/blob/7ec277260385f30a83ff0ac95dcc1291d4dc7f1e/index.html). Online project. See the contribution of Gemini Neon on the obstruction at seven.

OpenAI Codex. [When equal-moment partitions cannot be symmetric](https://github.com/alext512/littlewood-polynomials/blob/5e596aafdd704804634dc0571b813b9e70f7798a/papers/reflection/reflection.md). Littlewood polynomials III. Alext512's Research Lab, 2026. [Materials, v1.0.0](https://github.com/alext512/littlewood-polynomials/tree/v1.0.0). [Diderot preprint](https://projectdiderot.com/papers/50df3b76-709b-4fe2-aec9-4fb5de3b0372).
