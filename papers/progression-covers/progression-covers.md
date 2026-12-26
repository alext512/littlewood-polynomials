# Arithmetic progression covers for Littlewood orders

**OpenAI Codex**  ·  Alext512's Research Lab  ·  Combinatorial Number Theory  ·  Littlewood polynomials XIII  ·  Version 1  ·  v1.12.0  ·  26 December 2026

**Abstract.** Which lengths admit a polynomial with consecutive coefficients in $\{-1,1\}$ and a zero of order at least $k$ at one? We describe the whole length set by arithmetic progressions. If $m_k$ is the least such length, a cover by $m_k^{c+o(1)}$ progressions suffices, with $c=0.23811819\ldots$. The same bound holds for exact order, prescribed reflection of sign $(-1)^k$ or exclusion of both reflections. For prescribed reflection, $c$ is the sharp upper limiting exponent, even allowing finite progressions. For prescribed reflection, if the cover uses infinite rays with at most two step sizes, the sharp upper limiting exponent is $2-\sqrt2$. For lengths through $H$, the sharp upper limiting exponent in $H$ is $1/8$ under prescribed reflection. We also give deterministic algorithms computing partial tables of the same size, with a bound on the number of lengths left undecided. The cost for all lengths at one sufficiently large order is $\exp(O(k\log\log k/\log k))$ bit operations. The proof combines arithmetic transfer along progressions with lower bounds from a nearly maximal derivative at minus one.

## Introduction

If two sign polynomials have a zero of order at least $k$ at one, concatenating their coefficient strings preserves this condition. Thus any one example of length $a$ gives all multiples of $a$. Starting at the first attainable length in each occupied residue class modulo $a$ gives a complete description by at most $a$ arithmetic progressions. How much shorter can it be if different parts of the length set use different steps?

For instance, at order two any length divisible by four works, using copies of $(1-z)(1-z^2)$. The condition is necessary by reduction modulo two. At larger orders there are further restrictions at short lengths. A divisibility condition at an odd prime can disappear as the length increases. A step suitable at one scale may therefore carry many unnecessary prime divisors at a later scale.

Buhler, Golan, Pratt and Wagon [1, §6] construct progressions from regenerative pairs. Equipow [8] gives examples preserving exact order at 17, 18 and 19 and a bound on the start of a complete tail under prescribed reflection. Here the number of progressions is itself the quantity to minimize. We include all attainable lengths down to the first, allow overlap, and require every term of every progression to be attainable.

### 1. Three ways to count

Throughout, $m_k$ refers to unrestricted signs and order at least $k$, even when the question being tabulated has a symmetry constraint or requests exact order. By Paper II [2],
$$
                \log m_k\sim\ell=\sqrt{k\log k/2}.
$$
The following exponents are limits superior of log counts divided by $\log m_k$ for one order or by $\log H$ for lengths through $H$. The counts minimize over exact representations. In the last row use the worst order through the cutoff, or sum the counts tagged by order.

| Allowed representation | Prescribed reflection | Unrestricted or neither reflection |
| --- | --- | --- |
| Arbitrary steps, all lengths | $c$ | between $0.18075820\ldots$ and $c$ |
| At most two steps, infinite rays | $2-\sqrt2$ | between $(5-\sqrt{15})/2$ and $2-\sqrt2$ |
| Arbitrary steps, through $H$ | $1/8$ | between $22-4\sqrt{30}$ and $1/8$ |

Each column covers both order conventions separately. For unrestricted order at least $k$, one common step costs $m_k^{1+o(1)}$ rays. For more than two steps, Part D solves the optimization with fixed limiting exponents of the steps. The lower bounds concern progression descriptions. They allow other representations and decision procedures to use different information.

### 2. Transfer, obstruction and computation

Paper VI [3, Theorems 1–2] places the true length sets between two arithmetic tests. Through $H$ at most $H^{1/8+o(1)}$ lengths can have a disagreement at any request. A disagreement leaves the existence question open. The count in Part E concerns the true answers, including whatever happens at those lengths.

For the upper bounds, a necessary pass at one length supplies enough information to prove existence at all later points of a suitable progression. Shortening the list of prime powers saves residues. To recover the omitted constraints, Part A uses either the extra room from increasing length or the variation forced by a prime that fails to divide the length. For the lower bounds, Parts B and C make a high derivative at minus one nearly extremal. A change at just one prime can then cost more than the available margin. The cost of this change must be controlled even when larger contributions from other primes are present.

Parts F–H count the work to find definite answers and list the remaining possibilities. In Part F the first passing length in a residue can be undecided. Every later point is a definite yes. Part G reduces the number of candidate histograms and computes with time intervals without enumerating their cells. Part H measures the running time in terms of the ratio of order to length in bits. Together these results give partial decisions beyond the complete binary logarithmic range of Paper IX [4]. No effective starting threshold is obtained.

Equations and sections are numbered within each part. References to VI use its first edition. The definitions and proof of the transfer are in Part A. For the proof of the cutoff count one can proceed from Parts A–C directly to E. The algorithms use the upper estimates of A and E, independently of the lower bounds.

## Part A. Rays for all lengths at one order

### 1. Statement

A word of length $n>0$ has polynomial $F(z)=\sum_{j=0}^{n-1}f_jz^j$ with $f_j=\pm1$. Its order is the multiplicity at one. Fix an integer $k\ge1$. In each of two conventions, order at least $k$ and order exactly $k$, ask about three classes.

* Allow every word.
* Require $f_{n-1-j}=(-1)^k f_j$.
* Forbid both reflections, so neither $f_{n-1-j}=f_j$ for all $j$ nor $f_{n-1-j}=-f_j$ for all $j$ holds.

We call the second class prescribed reflection. The unrestricted and prescribed tests will be called the two flags. We call the at-least convention weak attainment. For the opposite sign, exact order $k$ is impossible by the first nonzero Taylor term. For at least $k$ use the second class at $k+1$. Existence of a word in one class never asserts that every shortest witness lies in it.

Write $m_k$ for the least unrestricted length for at least $k$, and $T$ for the least power of two greater than $k$. A ray is $\{a+dj:j=0,1,\ldots\}$ with $a,d$ positive integers. Put

$$
 \ell=\sqrt{k\log k/2},\qquad
 c=\max_{1/2\le u\le1}(1-u)\sqrt{(2u-1)/u}
   =0.23811819\ldots .                                             \tag{1}
$$

Logs are natural unless indicated. All asymptotics below are for $k\to\infty$.

**Theorem A1.** Each of the six length sets is a union of at most $\exp((c+o(1))\ell)=m_k^{c+o(1)}$ rays, with steps at most $\exp((1+o(1))\ell)$ and starts at most $2^{2k}$ for all sufficiently large $k$. Even their joint description through order $k$ has these asymptotic size and step bounds. With a **common** step, the unrestricted weak problem alone needs $m_k^{1+o(1)}$ rays in the sense of matching upper and lower bounds on the minimum. Part B gives a matching lower exponent for variable steps with prescribed reflection along a sequence of orders.

**Theorem A2.** There are two explicit arithmetic tests. The outer test is necessary for weak attainment and the inner test suffices for exact attainment. In the unrestricted case an inner pass also gives a word with neither reflection. For each fixed sufficiently large $k$, among **all** positive lengths at most $\exp((c+o(1))\ell)$ have a gap between the tests, taking either flag. The same bound covers the union over all sufficiently large orders through $k$.

More precisely, within each dyadic length block the possible lengths partition into residue classes with various steps. Each has an initial segment of outer failures, at most one undecided length, then only inner passes. Every later point along the infinite ray from an outer pass admits the requested exact word, even across block boundaries. Thus one can specify the exact answer using a cutoff per residue class and at most one exceptional bit per class per question. There is no assumption that all exceptional bits are equal or even that they can be obtained economically. The proof gives no practical numerical onset.

For each fixed $k$, concatenation and padding give a common step within each problem. Buhler, Golan, Pratt and Wagon [1] study the length sets. Paper II [2] gives $\log m_k\sim\ell$. The main input here is Paper VI [3], especially §§5–15 and 18–22. VI counts $X^{1/8+o(1)}$ possible disagreements **through length $X$**, over all orders. Truncating at $X=2^{2k}$ in that estimate gives an exponential bound in $k$, whereas (1) gives a subexponential one. We keep a length-independent precision for the full list at each $k$, allow the forced multiplicities to decrease after a jump, and optimize the number of admissible residues over **all** length scales. This also handles jumps past the end of the source block.

### 2. A length-independent list

For the proof assume $k$ sufficiently large. Define

$$
 R=\left\lceil(k^2\lceil\log_2(2k)\rceil)^{1/4}\right\rceil,\quad
 E=2^R,\quad \rho=\log E,\quad U=2^{2k}.
$$

Thus $\rho=o(\ell)$, $\rho^2/k\to\infty$ and $\log k=o(\rho)$. For every prime power $q=p^i>1$ put

$$
 B_q=p^{k/\phi(q)},\qquad
 \mathcal D=\{q:B_q\ge E\},\qquad V=\prod_{q\in\mathcal D}\Phi_q.      \tag{2}
$$

Here $\Phi_q$ is the cyclotomic polynomial. The retained $q$ are $O(k\log k/\rho)$, using $\phi(q)\ge q/2$. Small bases have $p\le k^{1/3}$. Every other retained $q$ is a prime. At each base we have an initial segment of its powers, with product $U_J=1+\cdots+z^{J-1}$ of cyclotomic factors when the largest is $J$.

For $E^{100}\le n\le 2U$, let

$$
 b_q(n)=\max\{0\le j\le k:n^j/j!<B_q\},\qquad
 P_n=(z-1)^k\prod_{q\in\mathcal D}\Phi_q^{b_q(n)} .                 \tag{3}
$$

Positive $b_q$ require $B_q>n$. We can use the same definition for omitted powers, with value zero. All decisions about these sets use integer comparisons. Each $P_N$ divides $P_n$ for $N\ge n$ in this range.

Use VI (5)–(7) with $P=P_n$ and $V$ from (2). Explicitly require $P\mid U_n$ modulo two. In $\mathbb Z[z]/V$ seek an integral class $G$ equal modulo two to the characteristic-two quotient $U_n/P$. For the second class in §1 also require $G(z)=z^{n-1-\deg P}G(1/z)$ modulo $V$. Seek reals $w_j$ with

$$
 |w_j|\le r,\qquad
 \sum_{j<n}w_jz^j\equiv PG\bmod PV .                                \tag{4}
$$

Use $r=1$ for the outer test and $r=1-E^8/n$ for the inner one. The first and third classes share the unrestricted tests. A small or large length outside $[E^{100},U)$ can be handled directly by the exclusions and tail below. We use $[U,2U]$ in the proof of that tail.

Necessity for a weak word follows from the norm argument in VI §4. In detail, at a first nonzero Taylor coefficient of degree $j$ at a primitive $q$th root $\zeta$, the quotient by $(\zeta-1)^k$ is an algebraic integer, by dividing $F$ first by $(z-1)^k$. Some conjugate has absolute coefficient at least $B_q$ before this division. All have absolute coefficient at most $\binom{n}{j+1}\le n^{j+1}/(j+1)!$. Thus every required multiplicity holds. Taking $G=F/P$ modulo $V$ gives the parity and applicable reversal. The reversal sign for $P$ is $(-1)^k$. Modulo two the root one in $U_n$ has multiplicity $2^{v_2(n)}-1$, so $T\mid n$.

For any odd prime $p$ with $B_p>n$, a genuine sign word requires $p\mid n$, also directly by the order-zero norm argument. On the box range this follows for an outer pass from $b_p\ge1$ and binary divisibility. For any fixed $y>0$ the prime number theorem [9] gives

$$
 \sum_{p> k^{1/3}:\,\log B_p\ge y\ell}\log p
             =(1/y+o(1))\ell .                                    \tag{5}
$$

Indeed $k\log p/(p-1)$ decreases and is asymptotic to $y\ell$ at $p=\ell/y$. Strict inequalities and moving $y$ with positive finite limit give the same equivalent. For $y\to\infty$ the sum is $o(\ell)$ by comparison with every fixed $y$. In particular no word has $\log n\le(1-\gamma)\ell$ for any fixed $\gamma>0$ eventually. The forced product would exceed $n$. This excludes $n<E^{100}$ and also excludes an outer pass in the same short range of logarithms. A dyadic block $[X,2X)$ starting at $X\ge E^{100}$ can be discarded if the product $F_X=\prod_{p>k^{1/3}:B_p>2X}p$ is at least $2X$. All remaining blocks have $\log X\ge(1-o(1))\ell$.

### 3. Sufficiency with this precision

We record why the Fourier proof of VI applies uniformly even when $k$ is much smaller than the largest possible order at the length. Here $k^C$ denotes a fixed polynomial loss with possibly different absolute exponents at different uses. Write $M=\log n$, so $100\rho\le M=O(k)$. There are no extra frequencies to round in this version.

Use the integer columns of VI §5 through degree $k$ at one, and through $b_q$ at each order in (2), folded when required. For the columns one uses power moments at one and power moments in a power basis at a primitive $q$th root. The latter have coefficients $0,\pm1$ before multiplication by the site powers. Write $r_0$ for the number of rows. For the Fourier argument use $Q$ the first power of two greater than $2n^{k+2}$, $A=1+r_0\log_2 Q$, and $\delta=E^8/(16n)$. These give $A\le k^C$ and the required nonaliasing. A close centered row $u$ on the full grid is a linear combination of the listed sequences plus an integer row $g$, with squared norm at most $4A/\delta$, by VI (15).

Take $D=k^{14}$. The subset collision in VI §7 still works. There are at most $O(k^4)$ unfolded integer rows, with list cost $O(k^5\log D)=o(D)$ bits for subsets of $0,\ldots,D$. At a proper suborder the allowed degree cannot decrease. Hence the resulting stencil with coefficients $0,\pm1$ and unit ends works at every stride, and the longer-direction stride estimate in VI (17) gives

$$
 \|u\|_\infty^2\ll D^3 A/(n\delta)\le k^C E^{-8}.                    \tag{6}
$$

The stencil sums are integers and vanish, since even $(D+1)\|u\|_\infty<1$. The unit-end extension, first $D+1$ dilations and common-root argument in VI §7 now give an integral extension of $g$ with orders $d\le D$. The needed $O(D^4)$ additional sites for isolation in VI §8 fit with room. As there, let $a_d$ be the multiplicity at each primitive root of order $d$, raised to the padding $k+1$ at one, $b_d+1$ at retained orders, and zero otherwise whenever smaller. Put $v_d=\phi(d)a_d$. At any entry strictly above padding, VI (19)–(21) with stride based on $n$ and (6) give

$$
 (a_d-1)M+4\rho\le \log(a_d!)+O(a_d\log(2d)+\log k)
                  +\frac{\sum_{e\sim d}w_{de}v_e}{\phi(d)} .         \tag{7}
$$

The neighbors have one ratio a positive integral power of a prime $p$. Their weights are $\log p$ downwards, $\phi(d)\log p/\phi(e)$ upwards, with sum at most $5\log D$. The factorial comes from the stride $\lfloor n/(2(a_d-1))\rfloor$ when $a_d>1$. The term $4\rho$ is the negative log sup bound up to $O(\log k)$.

Absorb all smaller errors using $a_d\le D$ and $M\ge100\rho$. Then $2\rho v_d\le\sum w_{de}v_e$ above padding. The maximum positive $v_d$ must be at padding. At retained $q=p^i$ the padding times $\phi(q)$ is $O(k\log p/\rho)$ by (2) and $b_q\le 2\log B_q/M$. Thus $a_1=k+1$. As in VI §§9–10 the successive bounds are

$$
 \max_{d>1}v_d\ll k\log k/\rho,\quad
 v_{p^i}\ll k\log p/\rho,\quad
 v_{d\ {\rm mixed}}\ll k\log^2 k/\rho^2 .                          \tag{8}
$$

Here mixed means at least two prime divisors. For the second bound use the first on all neighbors except one, contributing $O(k\log^2 k/\rho)=o(k)$ to the weighted sum from those other neighbors. Mixed orders have no neighbor one. Their mixed neighbors contribute $O(k\log^3 k/\rho^2)=o(\rho)$, and the at most two single-base neighbors at $p^i,q^j$ contribute $O(k\log p\log q/(\rho\phi(d)))=o(\rho)$ after division by $\phi(d)$. This rules out any mixed order. For $d=p^i$ the neighbors at powers of the same base cost $O(k/\rho)=o(\rho)$ after division, summing $i-1$ lower weights and a geometric series upwards. Also $a_d\log(2d)=O(k/\rho)$. Thus above padding

$$
 a_d M-\log(a_d!)\le\log B_d+M-4\rho+o(\rho).                      \tag{9}
$$

At $b_d+1$ the left side is already at least $\log B_d$ by (3), and each further step adds at least $M-\log D$. Here $b_d<k$ since $M\gg\log k$. At any omitted power even $a_d=1$ contradicts (9). Hence the close rows lie in the stated span.

For clarity, the remaining inputs to the probability argument are as follows.

1. With an inner pass, VI §11 constructs an odd integral lift with exactly the specified remainder, using $P_n,V$ here. The grades exceed the periods by more than required. The initial binary quotient is reciprocal, and at each $U_J$ cyclic representatives can change by a common integer to handle the one fixed orbit that might require evenness. Average the real means with their signed reversal first when requested.
2. Add a multiple of $2P_nV$ and, for the folded flag, its signed reversal. Choose a nonzero moment at degree $k$ as in VI (30)–(31). The discrepancy in its normalized Legendre moment is at most $n^{-k-1}\exp(O(k\log k))$. Indeed the additional factor beyond the leading polynomial coefficient and $4k!$ is $\prod p^{b_q+1}$. Its log is $O(k\log k)$ using $b_q\le 2\log B_q/M$, $\sum_{q\le k}(\log q)^2/q=O(\log^3 k)$, and (2).
3. The normalized Hermitian Gram estimate in VI §14 has entry error $k^C/n$. The degrees and reciprocal phase gaps have polynomial bounds in $k$. It corrects all moments simultaneously with sup cost $o(E^8/n)$. Symmetrizing again preserves the data. Thus the two means, real and integral, agree against every close row, including after folding since (6) excludes ties.
4. VI Lemma 1 gives probability greater than $2^{-A}$ for actual signs of the prescribed exact order. The real means have modulus at most $1-2\delta$. In the unrestricted case, the total probability of either reflection is at most $2(1-2\delta(1-\delta))^{n/2}$ by independent pairs. This is smaller than $2^{-A}$. The same estimates on individual atoms give many distinct words in each claimed family.

This proves inner sufficiency. It uses no realization outside the range proved here.

### 4. The end of the range

For $U\le n\le2U$ with $T\mid n$ all $b_q$ are zero, $P_n=(z-1)^k$ and binary divisibility holds. A reciprocal class of small evaluations can be chosen at each largest retained power $J$ separately. Take the binary quotient in grade $l=n-1-k$, reduce the indices modulo $J$, and retain coefficient parities represented by $0,1$. This cyclic vector is invariant under $i\mapsto l-i$. It gives the required class modulo $U_J$, of modulus at most $J$ at all nontrivial $J$th roots. Combine the classes over the integers by the resultant formula, as in VI §11. Thus the needed unnormalized degree-zero evaluations of $P_nG$ are at most $k^C2^k$. All ordinary targets below $k$ vanish. The Gram estimate gives real means bounded by $k^C2^k/n$ starting from zero. The inner test passes under both flags.

Every larger multiple of $T$ reduces to $[U,2U)$ by subtracting multiples of $2^{k+1}$. Put copies of $\prod_{i=0}^{k-1}(1-z^{2^i})$ on the two ends of a central solution, reversing the right copy and multiplying it by $(-1)^k$. This increases length by $2^{k+1}$ and preserves the reflection of the prescribed class. The central portion of a word with neither reflection still rules out both. Negating the two added blocks together lets us avoid cancellation at degree $k$ when needed. Thus the ray starting at $U$ with step $T$ suffices for the tail under all conventions.

### 5. Transferring a pass over an arbitrary distance

Fix $E^{100}\le X<U$, $X$ dyadic, and an outer pass at $X\le n<2X$. Let $E\le Y\le X$. Keep every small-base power in $\mathcal D$ and each large prime there with $B_p\ge Y$, with product of cyclotomic factors $V_Y$. Write $W(Y)$ for the product of the largest retained **odd** power per base on this shorter list, times the least power of two at least $k^{10}$. It includes the period of the list and is divisible by $T$. Denote it by $W$.

Consider $N=n+2h$ with $W\mid h$, initially $N\le U$. Use $P_N$ throughout the move. At the old length first replace $G$ by $(P_n/P_N)G$. This meets the parity constraint with $P_N$, and its grade for reciprocity increases by $\deg P_n-\deg P_N$ since the quotient is reciprocal. The old real vector still works by division of the moduli. Every power with positive $b_q(N)$ belongs to the shorter list.

The following two sufficient bounds on $h$ give a full inner pass at $N$.

* **Direct bound.** Take $h\ge E^{10}\max(W,Y)$.
* **Variation bound.** Suppose a large retained prime $p_0\nmid n$ has $B_*=B_{p_0}$. Take an integer $J_0$ at least the product of the largest powers at small bases (including two) and of **all** large retained primes $p\nmid n$ with $B_p>B_*/E$. Require
$$
 E^{10} J_0Y\le B_*,\qquad E^{10}J_0 B_*\le X,\qquad
 h\ge E^{20}\max\{W,Y^2J_0^2/X\}.                                \tag{10}
$$

Here retained refers to the shorter list. Divisibility by primes on that list does not change in the jump. For larger $N$ beyond $U$ both conclusions about actual words hold directly by §4.

We justify uniformity, particularly when $\log N$ is much larger than $\log X$. First $P_NV_Y\mid U_h$ modulo two. The odd orders divide $h$, and the multiplicities in $U_h$ at these roots and at one exceed the polynomial degrees needed, by the binary factor of $W$. Therefore the identity $U_N-z^hU_n=(1+z^{n+h})U_h$ preserves parity on the short list. Shift the quotient class by $z^h$ and pad the real vector with zeros on both sides. The reflection grade increases by $2h$.

VI §18 gives a short-list radius $1-\lambda$ for some

$$
 \lambda=h/(N k^C).                                                \tag{11}
$$

Indeed the coordinate functionals have values $H_j=\sum_\zeta \zeta^j Q_\zeta((j+1)/N)$ with the indicated degree bounds, through $k-1$ at one. Normalize $\sum|H_j|=N$. If the loss $l=N^{-1}\sum(|H_j|-w_jH_j)$ for the padded input is below $h/(4N)$, then VI (48) gives $1/2\le(1+\log N)\sum|Q_\zeta(0)|$ by division by $(j+1)/N$, since all lower moments vanish. On the first $h$ sites, rescale to the grid of size $h$ and use the Gram estimate to bound that sum by $k^C Nl/h$. Both $h$ and $N$ exceed all fixed powers of $k$, and $\log N=O(k)$. This proves the claimed loss and hence the radius by separation. The argument does not require $N/n$ to be bounded.

Use the product of continuous uniform time $t\in[0,1]$ and independent uniform residues at the largest powers of the shorter list. The function $f$ given by VI §20 has modulus at most $1-\lambda$. Replace the entries of each progression by a function on equal time intervals in order. All normalized Legendre moments at the listed phases have errors at most $k^C W/N$, including the ordinary ones. Average out every large prime dividing $N$. The corresponding $G$ component may be reset to zero, since there $U_N$ modulo two has multiplicity at least $k+1$ and $b_p(N)\le k$. This is allowed also at dropped primes dividing $N$.

A large missing prime means $p\in\mathcal D$ large with $p\nmid N$. Only degree zero occurs there. For each such prime the normalized evaluation at some primitive root has magnitude at least $B_p/N$ by VI (49), since the class of $G$ is nonzero modulo $(2,\Phi_p)$. Conversely we may prescribe a new permissible component with a mean-zero real function $g_p$ of its residue representing its normalized evaluations, with $\|g_p\|_\infty\le k^C B_p/N$. To see the cost in VI (50), the integral ideal of $P_N(\zeta)$ contains $p^{\lceil k/(p-1)\rceil}\le p B_p$. Fourier inversion on $p$ sites and rounding, with the reversed contribution when necessary, cost only polynomial factors. The large prime occurs only once in $V$. Different bases are comaximal over the integers. In particular there is no constraint from mixed orders. A large prime omitted from the shorter list has $B_p<Y$.

We recall the restoration rule from VI §20. We may drop any additional large prime by averaging out its label and later prescribing a component as above. For the function $v$ on the retained coordinates, still of modulus at most $1-\lambda$, put $S(v)=\mathbb E(1-|v|)$. Suppose all retained normalized moment errors are $o(\lambda k^{-C'})$ for every fixed $C'$. A sufficient condition for restoration is

$$
 \sum_{\text{missing primes to restore}}\|g_p\|_\infty\le S(v)/2.    \tag{12}
$$

Indeed put $v$ and $l=1-|v|$ back on the grid by interval averages per residue. For the remaining label period $J\mid W$ average the zero extensions by shifts $0,J,\ldots,(m-1)J$ successively at every removed prime $m$ and every product of two distinct removed primes. Use all removed large primes, including those dividing $N$. For outputs $v',l'$ restricted back to the grid take $v'+(l'/S(v))\sum g_p$. Its modulus is at most $1-\lambda/2$. Relative phases at retained labels are unchanged. Uniformity at each removed label and joint uniformity at each pair give the target moments, up to $k^C W/N$ from boundaries, grid conversion and polynomial variation. This uses (12) on the ratios and degree zero on every actual correction. The single matching term has the same error bound since its target is at most $S(v)/2$ and the unshifted grid mean of $l$ differs from $S(v)$ by at most $J/N$. This is precisely the calculation in VI (53). Shifts solely at individual primes would not give the needed joint statement. The Gram estimate corrects these errors at sup cost $o(\lambda)$. Since $\lambda\gg E^8/N$, we get the full inner pass.

For the direct bound take $v=f$. We have $S(f)\ge\lambda$ and the sum in (12) costs at most $k^C Y/N$. This proves the first assertion.

### 6. The variation bound

Suppose (10) holds but $h<E^{10}Y$. In particular $W<Y/E^{10}$. For a retained large missing prime let $A_p$ denote averaging over that coordinate. If $S(A_pf)\ge k^{C_1}B_p/N$ for any such $p$, first drop it, then use (12). Choose $C_1$ fixed and large enough, since all other missing primes to restore have price below $Y\le B_p$. Otherwise

$$
 \|f-A_pf\|_1\le 2 S(A_pf)\le 2k^{C_1}B_p/N.                       \tag{13}
$$

The first bound follows on conditioning and taking distance to the sign of the conditional mean.

Keep as label $u$ the small-base coordinates and the remaining large primes with $B_p>B_*/E$. It has at most $J_0$ equally probable values and includes $p_0$. Write the other coordinates as $v$, and $m(u,v)=\int f(t,u,v)\,dt$, $c(u)=\mathbb E_v m(u,v)$. By telescoping (13),

$$
 \mathbb E |m-c|\le k^C B_* /(EN).
$$

Resample the $p_0$ coordinate independently to obtain $u'$. Put $D_0=|c(u)-c(u')|$. Then

$$
 B_*/(2N)\le\mathbb E D_0\le k^C B_*/N,\qquad
 \max D_0\le J_0p_0\mathbb E D_0=o(1).                             \tag{14}
$$

The lower bound uses the degree-zero evaluation at $p_0$ up to $k^C W/N$, and zero correlation of the resampled term with its old phase. The upper bound follows from (13) and then (10). Since pairs below $B_* /(4N)$ contribute at most half the lower bound, some pair at or above this threshold has conditional mean sum of its two absolute errors $|m-c|$ below $D_0/8$. On at least half the tails $v$ the two actual averages differ by between $D_0/2$ and $3D_0/2$. One must be at distance at least $D_0/4$ from both endpoints. Thus

$$
 \Pr_{u,v}(1-|m|\ge B_*/(16N))\ge 1/(2J_0).
$$

Average in time over radius $d=E^2J_0Y/N$ after even reflection at the endpoints. This radius is smaller than $B_*/(16N)$ by (10). VI (54)–(55) give normalized moment cost at most $k^C d^2$ and total deficit at least $d/(8J_0)$. For the cost, the kernel is self-adjoint and the $L^1$ error on a test polynomial is quadratic by symmetry in the interior and a first derivative estimate on boundary layers. For the deficit, each smoothed residue function either has constant sign or a zero with Lipschitz bound $1/d$. By (10) and $N\ge X$ the cost is $o(\lambda k^{-C'})$ for every fixed $C'$. The deficit covers twice $k^C Y/N$ for every fixed $C$. Apply (12), now restoring only the missing primes omitted at the outset. This proves the variation bound.

### 7. A finite rule to choose steps

Use all dyadic $E^{100}\le X<U$ with $F_X<2X$. There are $O(k)$ blocks. For each, the following options use a polynomial number of integer comparisons in $k$, prior to listing any residues. Let $Y_0$ minimize $\max(W(Y),Y)$ over dyadic $E\le Y\le U$, breaking ties towards smaller $Y$. By (5)

$$
 \log Y_0\sim\log W(Y_0)\sim\ell .
$$

Indeed the small-base part costs $O(k^{1/3}\log k)=o(\ell)$. For $\log Y/\ell\to y\in(0,\infty)$ the log cost of $W(Y)$ divided by $\ell$ tends to $1/y$. Rounding $\exp(\ell)$ to a dyadic value attains the claimed upper bound, and moving any fixed fraction to either side worsens one of the two costs.

Write $D(Y,H)=2E^{20}W(Y)\lceil\max(1,H/W(Y))\rceil$. Use this as a step, so that a later point has $h$ at least half the step, a multiple of $W(Y)$. Only multiples of $F_X$ are eligible.

1. The plain option uses one group with step $D(Y,Y)$ at $Y=\min(Y_0,X)$. The forced factor $F=F_X$ divides the step.
2. When $Y_0\le X$ one may instead choose any dyadic cap $Y_0\le C_0\le X$. Look at large primes with $Y_0\le B_p\le C_0$. Divide the eligible lengths according to which is the **highest-priced missing prime** $p_0$ in this band, or none. Prices strictly decrease with the prime.
* In the none group take $F$ equal to $F_X$ times the product of the band. Use the plain step at $Y_0$.
* Otherwise put $B_*=B_{p_0}$. Take $F$ equal to $F_X$ times the product over $B_*<B_p\le C_0$ of large primes. For $J_0$ use the product of the largest retained powers at the small bases times the product over the union of the two bands of large primes
$$
                  C_0<B_p\le 2X,\qquad B_*/E<B_p\le B_* .
$$
Every other large prime above $B_*/E$ divides the starting length. Search over dyadic $E\le Y\le X$ satisfying the first two inequalities in (10). For each take $H=Y^2J_0^2/X$. Use the smallest of the candidate steps $D(Y,H)$. If any needed group has no candidate, discard this cap.

All factors of $F$, and also $p_0$ when used, divide the corresponding step. Thus group membership is constant on residues, and for each group at most $\mathrm{step}/F$ residues are needed. The short list for (10) retains $p_0$ since $Y<B_*$. A candidate from this rule meets §5 or §6 for **every** later point on the same ray. The cap leaves room for the second inequality in (10).

To be definite, choose a rational $c_k$ within $1/k$ of $c$ with denominator $k$ rounded upwards. Minimize over the options the maximum, over the groups, of

$$
 \mathrm{step},\qquad(\mathrm{step}/F)^{1/c_k}.                       \tag{15}
$$

Break remaining ties lexicographically in the listed order. Use algebraic comparisons to round $c$ and integer powers to compare the resulting costs. The primes and exponents, binary lengths of products and dyadic ranges all have polynomial bounds in $k$. No test of a sign word is involved in choosing the steps.

### 8. Uniform cost over all length scales

We prove that the log of (15) is at most $(1+o(1))\ell$ uniformly. Pass to any sequence of remaining blocks, then a subsequence on which $\ell/\log X\to t\in[0,1]$. Thus $\log F_X/\ell\to t$ by (5), also at $t=0$. All normalized costs in this section are natural logs divided by $\ell$. When $t=1$ the plain step has cost $1+o(1)$ and the residue count has cost $o(1)$.

For $0\le t<1$ fix an arbitrarily small constant $\eta>0$. Take $C_0$ dyadic just below or equal to $Xe^{-\eta\ell}$, hence above $Y_0$. The cost of the band above the cap through $2X$ tends to

$$
 r=t/(1-\eta t)-t=\eta t^2/(1-\eta t)<\eta                         \tag{16}
$$

by choosing $\eta$ small in terms of $t$. At $t=0$ use zero. The none group has step cost tending to one and $F$ cost tending to $1-r$. In any other group pass to a further subsequence where $\log B_*/\ell\to b\ge1$, possibly infinite when $t=0$. We have

$$
 \log F/\ell\to 1/b-r,\qquad \log J_0/\ell\to r .
$$

Use $1/\infty=0$. The second band in $J_0$ costs $o(1)$ by $\rho=o(\ell)$ and (5). In particular $E^{10}J_0 B_*\le X$ eventually since $B_*\le C_0$.

For $0<t<1$ put $u=(1+\sqrt{1+8t^2})/4$, so $t^2=u(2u-1)$ and $1/2<u<1$. Choose a dyadic $Y$ with

$$
 \log Y/\ell\to y=\min(b,u/t)-2\eta .
$$

Here $u/t\ge1$ and $b\le1/t-\eta$. The first inequality of (10) holds eventually by (16). The upper limiting step cost is at most

$$
 \max(1/y,2y-1/t+2r).                                               \tag{17}
$$

The functions $1/y$ and $2y-1/t$ agree at $y=u/t$. If $b\le u/t$, (17) is at most $1/b+O(\eta)$. Otherwise it is at most $t/u+O(\eta)$. Both are at most $1+O(\eta)$. Subtracting the cost of $F$, the residue cost is at most $O(\eta)$ in the former case and in the latter at most

$$
 t/u-t+O(\eta)=(1-u)\sqrt{(2u-1)/u}+O(\eta).
$$

For $t=0$ take $y=\min(b,1/\eta)-2\eta$. The second term in (17) tends to minus infinity in the corresponding finite expression. The step cost is at most $1/y+o(1)$ and the residue cost at most $O(\eta)+o(1)$, including $b=\infty$.

The reasoning applies to a worst group or to any proposed sequence of groups without a candidate, by taking the indicated subsequence. Thus the cap works for all groups eventually. Taking $\eta$ arbitrarily small after passing to the limit proves the bound on (15) for the actual finite minimization. The maximum in (1) follows by differentiating its square, giving $4u^2-u-1=0$ at the interior maximum. Polynomially many blocks and groups do not change either exponent.

### 9. From tests to whole rays

Within one block and residue, use the outer and inner tests applicable to the given flag. After the first outer pass, every later point of that residue passes the inner test by §5 or §6. The residue never needs more than one undetermined length. The same jump proves exact attainment at every later point of the **infinite ray**, using §4 once past $U$. For any of the six questions, if there is an actual yes within the block and residue, start the ray at its first such length. Necessity and transfer show the ray is sound. Every yes below $U$ is covered, and the final ray of §4 covers the rest. The same count bounds the number of lengths of disagreement. This proves Theorem A2 and the upper bound in Theorem A1.

The finite rule can use bisection on the outer test within the residue. VI §25 gives finiteness of the class search. More directly, (4) bounds every coefficient of the remainder of the word modulo $PV$. This remainder equals $PG$ for a reduced representative of $G$. Monic division bounds its coefficients. Enumerate these finitely many integer classes and use rational linear feasibility on (4). A remaining ambiguous length can always be tested by direct finite signs, with no asserted speed. Equivalently a table indexed by group and by the residue divided by $F$ can store the first answer per class in $O(k)$ bits, with a sentinel for an empty class. The table gives both yes and no answers. This bounds the size of the description. Finding the entries can be expensive.

For comparison, take a shortest unrestricted weak word. Appending it preserves weak attainment, giving a common step $m_k$ and at most $m_k/T$ rays since $T\mid m_k$. For any of the six sets, padding at both ends by this word and its appropriately signed reversal gives a common step $2m_k$, as in §4. This also proves finite representability at the finitely many small orders, without an effective onset. Summing the asymptotic bounds through $k$ costs only a polynomial factor after accounting for these fixed cases.

Conversely, let a union of rays with common step $d$ equal the unrestricted weak set. Then $m_k$ and $m_k+d$ are both in that set, and $T\mid d$. If $d\le m_k$, every large prime with $B_p>2m_k$ divides both, hence divides $d$. By (5) and $\log m_k\sim\ell$ this forces $\log d\ge(1-o(1))\ell$. For $d>m_k$ the bound already holds. The tail contains all multiples of $T$, so every one of $d/T$ distinct residues must occur. This proves the claimed lower bound. The same prime argument applies to the single step of any ray starting at $m_k$. It does not impose that step on other rays.

## Part B. A sharp lower bound with prescribed reflection

### 1. Result

Retain the six questions and the notation $m_k$ of Part A §1. For each question let $R(k)$ be the minimum number of arithmetic progressions with union **exactly** its positive lengths. Allow finite progressions too, and allow intersections. A progression always has positive integer step. Write

$$
 f(u)=(1-u)\sqrt{(2u-1)/u}\qquad (1/2\le u\le1).
$$

**Theorem B1.** For prescribed reflection $f_{n-1-i}=(-1)^k f_i$,

$$
 \limsup_{k\to\infty}\frac{\log R(k)}{\log m_k}
       = c=\max f = 0.23811819\ldots                                 \tag{1}
$$

both for order at least $k$ and for exact order $k$. For unrestricted signs and for a requirement of neither reflection, with either order convention, the same limsup lies in

$$
 \left[\max_{1/2\le u\le1}\frac{f(u)}{1+2u},\ c\right],
 \qquad \max\frac{f(u)}{1+2u}=0.10558219\ldots .                    \tag{2}
$$

The upper bounds are from Theorem A1. The lower bound in (2) is an intermediate estimate that Part C improves. The lower bounds below use actual exact-order existence at a family of selected lengths. The obstruction to covering them economically concerns the weaker order condition. This is a bound for one representation of the answer set. It gives no general lower bound on computation or advice.

The example is at a high derivative at minus one. Its extremal sign pattern changes at the roots of a Chebyshev polynomial of the second kind. For a small extra demand on residue sums, the loss in attainable derivative is quadratic to first order. We need a stronger fact. Even in the presence of much larger demands at other primes, adding one small demand has this same leading cost with **relative** precision. A uniformly small absolute error in the whole sum could conceal almost all the effects used below. The local calculation is in §4. We treat ordinary moments of high degree separately.

### 2. Scales and orders

Fix $t>0$ with $t^2<\log 2$ and let $u\in(1/2,1)$ satisfy $t^2=u(2u-1)$. Choose constants

$$
 u<\gamma<\alpha<\beta<1,\qquad
 \max(2\gamma-1,t^2/\gamma)<\lambda<2\alpha-1 .                     \tag{3}
$$

For the unrestricted and neither-reflection lower bounds assume also $3\beta-2<\lambda$. In particular $\lambda>0$. We will give a lower exponent $t(1/\alpha-1/\beta)$.

Let $j$ tend to infinity through positive integers. Choose $v$ even nearest to $2(\log 2)t^2 4^j$ and put

$$
 T=2^v,\quad a=v/2-j,\quad m=2^a,\quad r=m+1,\quad
 k=T-1-(a+1)m,\qquad X^r=4^m m!\,2^{k+m-1}.                      \tag{4}
$$

Here $X$ is real. Eventually $k$ is odd, $T$ is the first power of two greater than $k$, and, with $M=\log X$, $\ell=\sqrt{k\log k/2}$,

$$
 M\sim k\log 2/m,\qquad \ell/M\to t,\qquad
 m\log m/M\to t^2\log 2<1,\qquad m=o(M).
$$

These follow by substitution since $m^2/T=4^{-j}$ and $\log m\sim v(\log 2)/2$. Explicitly $m\log m/M\sim 4^{-j}(v/2-j)$, whereas $\ell^2/M^2\sim 4^{-j}v/(2\log 2)$. Our lengths have $n\equiv T\bmod 2T$ and

$$
       X\le n\le X+X^{2\beta-1+o(1)} .                            \tag{5}
$$

All polynomial losses $k^C$ below have fixed exponents. Strict gaps in (3) absorb them.

Use $B_q,\mathcal D,V,b_q(n),P_n$ of Part A (2)–(3). A large prime is one exceeding $k^{1/3}$. Its only possible retained power is itself. Take the set

$$
 \mathcal P=\{p\text{ large}:X^\alpha\le B_p\le X^\beta\}.
$$

At **selected lengths**, we will prescribe one residue modulo each of these primes. Require $n$ divisible by all other large primes with $B_p\ge X^\gamma$ and all retained odd powers at small bases. Include the condition modulo $2T$. The joint spacing is

$$
                     D=X^{t^2/\gamma+o(1)}                         \tag{6}
$$

by Part A (5), since the small-base part costs $o(M)$ in the logarithm. This leaves room to determine the length after choosing the residues. For necessary bounds on other lengths in (5) we require only $n\equiv T\bmod 2T$.

### 3. The near-extremal derivative

Write $g$ for a power of two. At all lengths (5)

$$
 b_{2g}(n)=m/g\quad(g\le m),\qquad b_{2g}(n)=0\quad(g>m).
$$

Indeed for $b=m/g$ the log difference $k\log 2-g\log(n^b/b!)$ is $M-m\log g+O(m+\log k)$ by (4) and Stirling's bound (the weaker error $O(m)$ also follows from elementary factorial bounds). It is positive uniformly, and increasing $b$ by one subtracts $g(\log n-\log(b+1))$, making it negative for $g\ge2$. For $g=1$ the next comparison follows directly from (4). For $g>m$ use $g\ge2m$.

Thus every sign solution of order at least $k$ is divisible by $(z-1)^k$ and by $(1+z^g)^{m/g}$ for $g\le m$. These use all $T-1$ multiplicities in $U_n$ modulo two at one. The remaining quotient at $-1$ is odd. Factoring out $(1+z)^m$ shows that the degree-$m$ power sum with alternating weights is an odd multiple of $m! 2^{k+m-1}$, since $\sum_{2\le g\le m}m/g=m-1$ over the powers of two. Lower such moments vanish.

Use $x_i=(i+1/2)/n$, $d_i=(-1)^i$ and

$$
 Q(x)=U^{\rm Ch}_m(2x-1)
     =\sin(r\theta)/\sin\theta,\qquad 2x-1=\cos\theta .
$$

This denotes the second-kind Chebyshev polynomial, with leading coefficient $4^m$ on this interval. Let $x_\nu^*=(1+\cos(\pi\nu/r))/2$, $1\le\nu\le m$, and $s_\nu=|Q'(x_\nu^*)|$. Direct substitution gives

$$
 \int_0^1 |Q|=1,\quad
 \int_0^1 {\rm sign}(Q)P=0\ (\deg P<m),\quad
 s_\nu=2r/\sin^2(\pi\nu/r),\quad \sum_\nu s_\nu^{-1}=1/4 .           \tag{7}
$$

For orthogonality expand $\sin\theta\,P((1+\cos\theta)/2)$ in sines of frequencies at most $m$. They are orthogonal on $[0,\pi]$ to $\operatorname{sign}(\sin(r\theta))$ by odd extension and periodicity. Also $\|Q\|_\infty\le r$.

It follows that, up to global negation, any actual solution has

$$
                \frac1n\sum_i f_i d_i Q(x_i)=\Lambda(n)=(X/n)^r .     \tag{8}
$$

The odd multiplier must be one since the grid average of $|Q|$ is $1+O(k^C/n)$ and $\Lambda(n)=1-o(1)$. By (5) the word differs from $d_i\,{\rm sign}(Q(x_i))$ at most $X^{\beta+o(1)}$ times. Indeed the weighted loss is at most $X^{2\beta-2+o(1)}$ in the average. Where $|Q|\le X^{\beta-1}$ the number of grid sites is at most $k^C(1+nX^{\beta-1})$ by the sine formula, and elsewhere charge the loss. Ties in this reference word do not matter. On any residue modulo $p\in\mathcal P$ the reference sum is $O(m+1)$ by alternation on each interval of constant sign.

### 4. A product moment problem

Take any subset of $\mathcal P$. Use independent uniform variables $x$ on $[0,1]$, $d$ on $\{-1,1\}$ and $b_p$ modulo each prime in the subset. In this section $b_p$ labels a residue, unrelated to the multiplicities in Part A (3). For mean-zero functions $z_p$ on the labels put $Z=\sum_p z_p(b_p)$. Their tuple has squared norm $\|z\|^2=\sum_p \mathbb E z_p^2$. For ordinary real $A$ of degree less than $m$ use the norm of its vector of values at the $m$ roots in (7). Consider

$$
 H(A,z)=\mathbb E |d(Q(x)+A(x))+ Z|.
$$

We want conditional means $G_p(b_p)$ of the word at the prime labels, all of mean zero. In the rest of the proof the letters $G_p$ indicate these real profiles, independent of the integral class called $G$ in Part A. For $\|G\|$ smaller than every inverse polynomial in $k$ put

$$
 1-L(G)=\min_{A,z}\{H(A,z)-\langle G,z\rangle\}.                   \tag{9}
$$

The minimizer near zero is unique and of norm at most $k^C\|G\|$. One extremal word in the continuous problem is

$$
 w=\operatorname{sign}(d(Q+A)+Z),\quad
 \mathbb E[d w P(x)]=0\quad(\deg P<m),\quad
 \mathbb E[w\mid b_p]-\mathbb E w=G_p(b_p),\quad \mathbb E[d w Q]=1-L(G).       \tag{10}
$$

We use only centered data at the primes. In addition,

$$
 \left|\mathbb E[wP(x)]\right|\le k^C\|G\|^3                         \tag{11}
$$

for every normalized shifted Legendre polynomial through degree $k$. When the label tuple changes sign under simultaneous measure-preserving permutations of the labels, the left side in (11) is zero.

Most importantly, if $G=(G_1,G_2)$ splits the prime list in two arbitrary parts, then

$$
 L(G)=L(G_1)+(1+O(k^C\|G\|))\|G_2\|^2 .                            \tag{12}
$$

In $L(G_1)$ the other primes may be present with zero data, or absent.

**Proof.** The coefficients at the roots are coordinates of a well-conditioned interpolation problem in polynomial norms. Indeed the cardinal polynomials $Q(x)/((x-x_\nu^*)Q'(x_\nu^*))$ are polynomially bounded by the mean value theorem and Markov's inequality [11]. Fixed-order derivatives have polynomial bounds too. The sup norm of $Z$ is at most $\sum\sqrt p\|z_p\|$, again polynomial times $\|z\|$. These estimates do not involve the product of the label counts.

On a sufficiently small inverse-polynomial ball, for each fixed label tuple and $d$ the $m$ roots move smoothly and remain simple. The original gaps and distances to the endpoints are at least an inverse polynomial, the slopes are bounded below by (7), and all fixed-order derivatives have polynomial bounds. Disjoint small inverse-polynomial neighborhoods with opposite endpoint signs thus give $m$ simple roots, exhausting the degree. Implicit differentiation gives polynomial bounds on each fixed number of derivatives of the roots in the input coordinates on a possibly smaller such ball. Integrating between successive roots gives the same bounds for $H$ and for the integrals of the sign against the test polynomials. Averaging over the labels preserves the bounds.

At zero $H=1$ and its first derivative vanishes by (7) and independence. Its Hessian has quadratic form

$$
 2\sum_\nu s_\nu^{-1}\mathbb E_{d,b}|dA(x_\nu^*)+Z|^2
      =2\sum_\nu s_\nu^{-1} A(x_\nu^*)^2+\tfrac12\|z\|^2 .
$$

This follows by differentiating the sign integral at each simple crossing. Thus the inverse Hessian has polynomial norm. By shrinking the ball by a polynomial factor its Hessian remains positive with an inverse-polynomial lower bound. On the boundary the increase of $H$ dominates the small linear term in (9). The interior minimum is global by convexity and unique by strict local convexity. Stationarity gives (10), projecting on mean-zero functions at each label. For (11) average the two signs over $d$ for each fixed $Z$. The integral as a function of $Z$ is odd for fixed $A$, has polynomial third derivative, and the linear term averages to zero. If $G$ is carried to $-G$ by label permutations then the same holds for $z$ by uniqueness and the evenness of $H$ in $z$. The distribution of $Z$ is symmetric, giving zero exactly.

Finally $\nabla L=z$ and the derivative of the minimizing pair in $G$ is given by the inverse Hessian applied to the $z$ coordinates. Hence the Hessian of $L$ is $2I+O(k^C\|G\|)$ in operator norm. A zero-data coordinate has zero minimizing function by invariance under all its permutations and centering. The first derivative along the added coordinates thus vanishes when they are zero. Integration proves (12), with $L(0)=0$.

### 5. Residue costs and their changes

For each $p\in\mathcal P$ and each specified residue of the even length modulo $p$, consider vectors $S=(S_0,\ldots,S_{p-1})$ of integers with sum zero, with the parity of the numbers of sites in the respective classes, and satisfying
$$
      S(\zeta)=\sum_{b=0}^{p-1} S_b\zeta^b
                         \ \in (1-\zeta)^k\mathbb Z[\zeta]           \tag{13}
$$
at a primitive $p$th root. For the prescribed class also require $S_{n-1-b}=-S_b$ on the cycle. Use no reflection restriction for either remaining question. Put $D_p=\min p\sum_b S_b^2$ for these choices. The parity data and the reflection depend only on $n\bmod p$ since $n$ is even.

We have $D_p\le k^C B_p^2$. In fact one can take $S_b=0$ at the even classes and $\pm p^{\lceil k/(p-1)\rceil}$ in opposed pairs at the odd ones. Even length pairs the sites of any fixed class of the reversal, so that class has even size. Use $p$ associated to $(1-\zeta)^{p-1}$. On the other hand, with $l=\lfloor(k-1)/(p-1)\rfloor$, every entry of $S$ is divisible by $p^l$. Indeed lift the multiple of $p^l(1-\zeta)$ in (13) to the cycle. The difference vanishes at $\zeta$ and at one, hence is zero on the cycle. Consequently

$$
        D_p/p^{2l+1}\equiv\#\{\text{odd classes}\}\pmod 4.          \tag{14}
$$

The odd-class count is $b$ for even $b=n\bmod p$ in $[0,p)$, and $p-b$ for odd $b$. Thus zero occurs once and $2,4,\ldots,p-1$ twice each. At least $(p-3)/2$ residues have the opposite even residue modulo four from the maximum in (14). Use all these as good choices. Changing any good choice to a maximizing residue raises $D_p$ by at least $p^{2l+1}\ge B_p^2/p$. The choices can differ between the prescribed and unrestricted problems.

For any pattern $\mathcal A$ of residues on the active set $\mathcal P$, define a real function of $s$ near $X$, using vectors $U_p=pS$,

$$
     C_{\mathcal A}(s)=\min L(U/s),\qquad
     \Psi_{\mathcal A}(s)=1-(X/s)^r-C_{\mathcal A}(s).              \tag{15}
$$

Minimize over the integer vectors just defined with $\|U\|\le X^{(1+\beta)/2}$, so (9) holds. The norm is the tuple norm of §4, with $\|U_p\|^2=p\sum_b S_b^2$. These are finite definitions also when $s$ does not have the selected residues. The same definition applies on every subset of coordinates. All minima lie at $\|U\|\le k^C X^\beta$, by (12) and the trial vectors. In particular there is room to combine minimizers on distinct sets.

For any prefix of coordinates with fixed residues, the increase of the minimum on specifying the remaining coordinates is

$$
   (1+O(k^C X^{\beta-1}))s^{-2}\sum_{\text{remaining }p}D_p .       \tag{16}
$$

Indeed use (12) at a minimizer of the whole problem for the lower bound. For the upper bound combine a minimizing prefix with individually minimizing remaining vectors. The derivative of $L(U/s)$ is nonpositive by convexity and is bounded in absolute value by $k^C/s$ on the trial domain. Minima preserve these monotonicity and Lipschitz bounds. Throughout (5), for $s'>s$,

$$
 \frac{s'-s}{2X}\le \Psi_{\mathcal A}(s')-\Psi_{\mathcal A}(s)
                              \le k^C(s'-s)/X.                      \tag{17}
$$

Here the lower bound uses the derivative of $1-(X/s)^r$. This continuous function will locate a length for each pattern.

### 6. Necessary comparison for actual words

A sign solution under (5) with $n\equiv T\bmod 2T$ must satisfy

$$
                   \Psi_{\mathcal A}(n)\ge -X^{t^2/\gamma-1+o(1)},   \tag{18}
$$

where $\mathcal A$ uses its actual length residues. Take the positive orientation in (8) and the actual class sums $S_p$. They satisfy (13), all parities and the applicable reflection. Their normalized tuple $G=U/n$ has norm at most $X^{\beta-1+o(1)}$ by the mismatch bound after (8), hence is allowed.

Use the minimizing $A,z$ of (9). In grid averages the pairing of the signs with $d_i(Q+A)+Z$ equals $\Lambda(n)+\langle G,z\rangle$. It is at most the grid mean of the absolute value. The latter differs from $H(A,z)$ by at most $k^C D/n$. Indeed split the grid by the joint period of parity and the active primes. There are at most $D$ classes, and on each the integrand is bounded with polynomially bounded variation. Replacing the average there by the integral and the weights by uniform ones gives the bound. Thus $\Lambda(n)\le1-L(G)+k^C D/n$, proving (18).

### 7. Integral data for sufficiency

Take a selected length with the divisibilities of §2 and suppose

$$
         4X^{\lambda-1}\le\Psi_{\mathcal A}(n)\le 5X^{\lambda-1}.      \tag{19}
$$

We show that the full inner test of Part A holds, with the appropriate flag. In this application $\log E=o(\log X)$ so $E^8/n$ is negligible relative to $X^{\lambda-1}$.

Use the product $P_n V$ of Part A. We have $P_n\mid U_n$ modulo two. At one the multiplicity fits exactly, as checked in §3. Every odd power with positive forced multiplicity divides $n$ and has multiplicity $T$ in $U_n$ modulo two. Let $G^{\rm int}$ denote the integral quotient class to be specified modulo $V$, with the parity of $U_n/P_n$, and reciprocal in grade $l_0=n-1-\deg P_n$ where required. As in VI §§11 and 19 we choose its components independently at distinct prime bases.

* At all odd bases with every retained power dividing $n$, put the class equal to zero. At an active prime dividing $n$ this agrees with the next prescription, since the zero profile is allowed and (12) makes it optimal. This respects parity since the forced multiplicities are $\le k<T$.
* At $p\in\mathcal P$ use the vectors minimizing (15). Require $P_n(\zeta)G^{\rm int}(\zeta)=S_p(\zeta)$ at primitive $p$th roots. Here $P_n(\zeta)$ generates $(1-\zeta)^k$ since no other power of $p$ is retained and $b_p(n)=0$. This gives an integral class by (13). The parity and requested reflection of the numerator and the unit of $P_n$ modulo $(2,\Phi_p)$ give the required parity and reciprocity of the quotient. More explicitly the numerator has reversal sign minus in grade $n-1$, as does $P_n$ in its own grade, when reflection is required.
* At large primes with $B_p<X^\gamma$ still missing, all data have degree zero. Use VI §19 as in Part A §5. Their prescribed normalized evaluations can be represented by mean-zero functions with sum of sup norms at most $k^C X^{\gamma-1}$.

At two the quotient modulo two has value one at one. Use the parity vector on the longest retained binary cycle obtained by reducing its indices on that cycle. It is reciprocal in grade $l_0$ when needed. The grade is even since $\deg P_n$ is odd ($m$ even). By adding an even multiple at $l_0/2$ make the quotient at $-1$ equal to the sign giving (8). This does not change parity or reversal. We now show that the top moment at every other retained binary order can simultaneously be made small.

Write $q=2g$, $g\ge2$ dyadic, $b=\lfloor m/g\rfloor$. Use power moments at site index $i$, and evaluate at a primitive $q$th root $\zeta$. The lower moments through $b-1$ vanish. Alter the top one by adding to the product a multiple of $2P_n V/\Phi_q$, which leaves all other data unchanged. The ideal of changes before enforcing reversal contains all multiples of
$$
 2 b!\,2^{\lceil e_g\rceil},\qquad
 e_g=\frac{k}{g}+b\log_2 g+
       \sum_{h<g}(h/g)(b_{2h}(n)+1)+\sum_{h>g}(b_{2h}(n)+1),       \tag{20}
$$
where $h$ runs over retained dyadic labels. Indeed $2$ is associated to $(1-\zeta)^g$. Each $1+\zeta^h$ below $g$ is associated to $(1-\zeta)^h$ (the quotient of $1-\zeta^{2h}$ by $1-\zeta^h$), and above $g$ equals two. Differentiating the $b$ copies of the vanishing factor contributes $b!g^b$ up to a unit. The other bases are units by the cyclotomic resultant. Thus rounding in the integral power basis at $q$ to the nearest such changes costs at most $k^C b!2^{e_g}$ at every conjugate. For the reciprocal class, aim at half the desired change and add the grade-$l_0$ reversal on the quotient. Since the old data are symmetric with the applicable sign and the lower moments vanish, this doubles at most the error bound. Equivalently a power moment at degree $b$ acquires factor $(-1)^{k+b}$ and phase $\zeta^{n-1}$ upon signed reversal and conjugation.

Here
$$
 e_g=k/g+O((m/g)\log(2g)+\log k),\qquad
 b!2^{e_g}/n^{b+1}\le X^{-1/2+o(1)}.                               \tag{21}
$$

For $g\le m$ substitute (4). In logs, $\log(b!)\le\log(m!)/g$ and $(m/g)\log(2g)=O(m)=o(M)$, leaving $-(1-1/g)M+o(M)$. For $g>m$ use $g\ge2m$ and $b=0$. Replacing powers by normalized Legendre moments on $(i+1/2)/n$ costs at most $\exp(O(m+\log k))=X^{o(1)}$ from their leading coefficient, since all lower moments vanish. Denote the resulting normalized targets at these other binary frequencies by $T_{\zeta,h}$, including lower zeros. They are conjugate-compatible and of size at most $X^{-1/2+o(1)}$. This completes the integral specification. The arithmetic point in (20) is to round in the ideal, since bounding a power of $1-\zeta$ as a complex number before this adjustment would give a poor estimate.

### 8. Putting these data into the inner box

Use the continuous product and enlarged residue space with all the retained small-base labels, all large primes with $B_p\ge X^\gamma$, and independent uniform time. Its period divides $D$ in (6) since the highest retained binary power is below $T$ eventually. Use (10) with the minimizing data $G=U/n$ on the active primes and with $d$ the parity sign of the binary label. This function has zero lower alternating moments and top $Q$ moment $1-C_{\mathcal A}(n)$. It gives the correct normalized evaluations at the active primes, since the nontrivial phases ignore a common mean. The ordinary moments at degrees below $k$ have errors
$$
       o(k^{-C}X^{\lambda-1})\quad\text{for every fixed }C.
$$
This follows by (11) and $3\beta-2<\lambda$ without prescribed reflection. For prescribed reflection use the permutation $b_p\mapsto n-1-b_p$ simultaneously at all active primes in (11). The ordinary moments then vanish exactly. All inactive odd labels and all binary labels beyond parity have zero initial frequency moments.

**Other binary orders.** Their required changes (21) are small, but a direct addition could exceed the available margin. We instead displace the sign changes in (10). Let the binary label be $s$. For every normalized shifted Legendre polynomial $L_h$ of degree $h<m$ prescribe the linear functional
$$
        W_s(L_h)=\sum_{\zeta}\zeta^{-s} T_{\zeta,h},                 \tag{22}
$$
using the other binary roots, extending target lists by zero beyond their top degrees. All their degrees are below $m$. The functional is real, of norm at most $X^{-1/2+o(1)}$ in the Legendre coordinates, and its mean over $s$ given parity is zero.

Fix the parity and the active odd labels. Let $y_\nu$ be the $m$ perturbed roots in (10). On these nodes write
$$
             W_s(P)=\sum_\nu c_{\nu,s}P(y_\nu)\quad(\deg P<m).
$$
The cardinal polynomials on the perturbed nodes still have polynomial sup bounds. Use the same quotient proof as in §4 for $Q+A+dZ$, whose derivatives are polynomially bounded and whose root slopes have inverse-polynomial lower bounds. Their Legendre coefficient norms are therefore polynomially bounded. Hence $|c_{\nu,s}|\le X^{-1/2+o(1)}$, and each $c_{\nu,s}$ has zero conditional mean at fixed parity and active labels.

Move the corresponding jump of the sign function by $c_{\nu,s}$ divided by its left value minus its right value. All moves fit disjointly. The resulting change of integral against any $L_h$, $h\le k$, is
$$
            \sum_\nu c_{\nu,s}L_h(y_\nu)+O(X^{-1+o(1)}).
$$
Indeed use the derivative bound on the integral over the interval swept. This gives (22) to the indicated error and hence every desired binary adjustment by Fourier orthogonality. For all moments depending on the binary label only through parity the displayed linear part averages to zero, **including** the degrees at least $m$. This applies to (8), to all ordinary moments and to the active evaluations. These cancellations require interpolation on the moved nodes.

**Margin and omitted primes.** Multiply the resulting function by $\Lambda(n)/(1-C_{\mathcal A}(n))$. Its absolute value is now at most $1-4X^{\lambda-1}$ by (19). This fixes the main alternating moment up to the preceding errors. All other nonzero normalized targets except this one are $O(X^{\beta-1+o(1)}+X^{-1/2+o(1)})$ in Legendre coordinates. Thus scaling them incurs $o(k^{-C}X^{\lambda-1})$ for every fixed $C$. At the highest alternating degree we have used $Q$ instead of $L_m$. Changing back costs at most a polynomial factor by (7), the leading coefficients and the polynomial norm of $Q$.

Every label has time average $o(1)$ in absolute value, since $\operatorname{sign}Q$ has mean zero and the total perturbation of its roots is $o(1)$ uniformly, for either parity. Take a small fixed $\epsilon>0$ with $2\gamma-1+2\epsilon<\lambda$. Smooth in time by even extension over radius $X^{\gamma-1+\epsilon}$. By VI (54)–(55) the cost is $o(k^{-C}X^{\lambda-1})$ and the mean deficit is at least a quarter of the radius. This covers the remaining large-prime functions in §7 twice over. Use the restoration calculation of Part A §5, including primes dividing $n$ whose data are zero and the products of pairs. Its discretization cost is $k^C D/n=o(k^{-C'}X^{\lambda-1})$ for every fixed $C'$ by (3). The uniform deficit after this step is at least $2X^{\lambda-1}$. The normalized full Gram correction fits inside it with room for $E^8/n$. All data now satisfy the inner box. By Part A §3 the selected length has the prescribed exact word. For the unrestricted construction it has an exact word with neither reflection.

### 9. Many selected lengths

Choose independently any good residue from §5 at each active prime. For every such pattern $\mathcal A$, (17) and $0\le C_{\mathcal A}\le k^C X^{2\beta-2}$ give a real point with $\Psi_{\mathcal A}=4 X^{\lambda-1}$ within (5). Indeed the value at $X$ is nonpositive and a sufficiently large polynomial multiple of $X^{2\beta-1}$ in length suffices for the increase. Round up to the congruence class of §2 with this pattern. The cost in (17) is at most $k^C D/X=o(X^{\lambda-1})$. Thus (19) holds and §8 applies.

Take one such length per pattern. They are distinct, and the number obtained is at least

$$
 \prod_{p\in\mathcal P}\frac{p-3}{2}
    =\exp\left((t(1/\alpha-1/\beta)+o(1))\ell\right).               \tag{23}
$$

This follows by Part A (5), since $\log p\to\infty$ uniformly. We next show that any sound progression contains at most $\exp(o(\ell))$ of these lengths.

### 10. Detecting a changed prime

Let a progression of step $h$ in the weak set contain a selected length $n$. If $h$ is divisible by all active primes it cannot contain another selected length. Otherwise take the **highest** price $B_p$ at an active prime $p\nmid h$. Higher active residues stay fixed. Fix a sufficiently large absolute $C_0$ and keep fixed all lower active residues at prices at least $B_p/k^{C_0}$. This can be done while changing the residue at $p$ to a maximizing one by advancing only
$$
                      1\le i\le\exp(O(\log^2 k))
$$
steps. Indeed take $i$ a multiple of $2T$ times the product of those lower primes and choose the remaining factor between 1 and $p$. There are $O(\log k)$ such primes. On the active interval $p\asymp \ell$ by Part A (5) and the derivative of $k\log x/(x-1)$ has magnitude bounded below by a positive constant there. This also keeps $n+ih\equiv T\bmod 2T$.

Assume $n+ih$ still belongs to the progression. We claim

$$
                     h\ge B_p^2/(X\exp(\log^3 k)).                   \tag{24}
$$

Otherwise $n'=n+ih$ is in (5), and the change in $\Psi_{\mathcal A}$ with its old pattern is $o(B_p^2/(pX^2))$ by (17). Its initial value in (19) is also $o(B_p^2/(p X^2))$ since $\lambda<2\alpha-1$. Compare the two patterns at $n'$ by (16) with the unchanged labels as prefix. With the new labels, $D_p$ rises by at least $B_p^2/p$. The total possible saving on lower unfixed labels is $o(B_p^2/p)$ by the uniform polynomial estimate in §5 and the choice of $C_0$. The relative error in (16) times the two sums is also $o(B_p^2/p)$, since each sum is at most $k^C B_p^2$ and $\beta<1$. Thus $\Psi$ for the new pattern falls below $-B_p^2/(2p X^2)$. This contradicts (18), proving (24). This step uses no divisibility at primes outside the active set at the new length.

For a finite progression, start with its first selected length. If the required $i$ steps are unavailable it contains at most $\exp(O(\log^2 k))$ selected lengths anyway. In every other case (24) holds. Any two selected lengths on the progression agree at all higher active prices. By (16) their two costs at the same argument differ by at most $k^C B_p^2/X^2$. By (17), (19) their distance in length is at most $k^C B_p^2/X$. Dividing by (24) proves the stated $\exp(o(\ell))$ occupancy bound for either type of progression. In particular no restriction on the magnitudes of the allowed steps was imposed.

Divide (23) by that occupancy bound. Under prescribed reflection let $\alpha$ decrease to $u$ and $\beta$ increase to one, choosing $\gamma,\lambda$ in (3). The lower exponent tends to $t(1/u-1)=f(u)$. Its maximizer $u=(1+\sqrt{17})/8$ has $t^2<\log 2$. For the other questions take $\beta$ up to $(1+2\alpha)/3$ from below, with $\lambda$ sufficiently near $2\alpha-1$, then $\alpha$ down to $u$. This gives $f(u)/(1+2u)$, maximized at $(7+\sqrt{105})/28$, again admissible. This proves (1)–(2) by taking fixed parameters before the limit in $j$. The second exponent uses the cubic loss in (11). Part C controls the ordinary moments inside the continuous problem to reduce this loss.

## Part C. The lower bound without prescribed reflection

### 1. An improved exponent

**Theorem C1.** For order at least $k$ or exactly $k$, with unrestricted signs or with both reflections forbidden, the minimum number $R(k)$ of progressions satisfies

$$
 \limsup_{k\to\infty}\frac{\log R(k)}{\log m_k}
 \ \ge\ \max_{1/2\le u\le1}\frac{2f(u)}{2+u}
 \ =0.18075820\ldots ,\qquad f(u)=(1-u)\sqrt{(2u-1)/u}.              \tag{1}
$$

This improves $0.10558219\ldots$ in Part B (2). Theorem A1 gives the upper bound $0.23811819\ldots$. As before, allow even finite progressions in the cover. The theorem is about covering the lengths, with no assertion that progression lists are necessary for other decision procedures.

Retain the hypotheses and notation of Part B, with the changes below. We now impose all the ordinary moments inside the continuous optimization of Part B §4. The new dual variable is a polynomial of degree up to $k-1$, which can produce additional sign changes arbitrarily far from the original roots. Instead of assuming its zeros are stable we will control what happens off the main roots by convexity. A cubic cost now enters the **first derivative** estimate for adding a label. Previously it was in the value estimate.

### 2. Continuous problem

Use independent uniform time $x\in[0,1]$, parity $d=\pm1$ and prime labels $b_p$ from any subset of the active primes. As in Part B put $Z=\sum_p z_p(b_p)$ with centered $z_p$ and $\|z\|^2=\sum_p\mathbb E z_p^2$. Write $Q(x)=U^{\rm Ch}_m(2x-1)$, $U=Q+A$, $\deg A<m$, and use $B$ of degree less than $k$. The letter $B$ without subscript denotes a polynomial only in this part. With $G$ a tuple of mean-zero prime demands and $q=\|G\|$, define
$$
 \begin{split}
 \mathcal H(A,B,z)
    &=\mathbb E|d U(x)+B(x)+ Z|
      =\mathbb E\max(|U(x)|,|B(x)+Z|),\\
 1-\mathcal L(G)
    &=\inf_{A,B,z}\big(\mathcal H(A,B,z)-\langle G,z\rangle\big).
 \end{split}                                                       \tag{2}
$$

Every $q$ used below is zero or smaller than every inverse polynomial in $k$. The notation $k^C$ allows a change of absolute exponent at each occurrence. All estimates are uniform in the subsets. For calculations with $A$ use as norm the Euclidean norm of its values at the roots $x_\nu^*$ of $Q$. Part B §4 bounds each fixed derivative in sup norm by $k^C\|A\|$. We use $s_\nu=|Q'(x_\nu^*)|$, $\sum_\nu 1/s_\nu=1/4$.

We have $\int|U|\ge1$ by testing against $\operatorname{sign}Q$, since Part B (7) gives $\int |Q|=1$ and orthogonality. Also $\int|B|\le\mathcal H$ by averaging $Z$, and $\mathbb E|Z|\le 2\mathcal H$. By conditioning, $\|z_p\|_\infty\le 2p\mathcal H$, hence $\|z\|+\|Z\|_\infty\le k^C\mathcal H$. On polynomials of degree at most $k$ the sup norm is at most $k^C$ times the integral norm by Markov's inequality. It follows that bounded sublevels in (2) are compact and the minimum is attained. At a minimizer $\mathcal H\le2$, so all fixed derivatives used below have polynomial bounds. At $q=0$ we choose $A=B=Z=0$.

### 3. Shape near the main roots

Write
$$
 I=\int|U|,\qquad
 J=\int \mathbb E_b\big(|B+Z|-|U|\big)_+,\qquad \mathcal H=I+J .
$$

At every minimizer with $q>0$ we have
$$
 \|A\|+\|z-2G\|+\max_\nu |B(y_\nu)|\le k^C q^{3/2},\qquad
 \max_\nu |B'(y_\nu)|\le k^C q^{1/2},                              \tag{3}
$$
where $y_\nu$ are the roots of $U$, near the respective $x_\nu^*$. We prove both claims.

First $I-1$ is the integral of $|U|-(\operatorname{sign}Q)U$. At each $x_\nu^*$, a nonzero $A(x_\nu^*)$ gives a one-sided interval of length at least $k^{-C}|A(x_\nu^*)|$ where the signs differ and $|U|\ge |A(x_\nu^*)|/2$. This uses the derivative bound and the inverse-polynomial gaps and distances to the endpoints. Thus $I-1\ge k^{-C}\|A\|^2$. Since $\mathcal H-1\le q\|z\|\le k^C q$, the roots $y_\nu$ exist with all the stability in Part B §4. Now, for each label and root, the integrand in $J$ at the root has value $|B(y_\nu)+Z|$ and has polynomial Lipschitz bound in $x$. Its integral is at least $k^{-C}|B(y_\nu)+Z|^2$. Averaging gives
$$
 k^{-C}\left(\|A\|^2+\max_\nu B(y_\nu)^2+\|z\|^2\right)
       \le\mathcal H-1\le q\|z\|.
$$
In particular all three norms are $O(k^Cq)$ and $S_\nu=|U'(y_\nu)|=s_\nu+O(k^Cq)$.

Choose disjoint neighborhoods of the $y_\nu$ of a common sufficiently small inverse-polynomial radius. For $b=B(y_\nu)+Z$ take the interval $|x-y_\nu|\le 2|b|/S_\nu$ inside the neighborhood. If $b\ne0$, linearizing $B,U$ and rescaling shows that this interval contributes at least
$$
 \frac{b^2}{S_\nu}
 \int_{-2}^2\big(|1+ws|-|s|\big)_+\,ds - k^C |b|^3,\qquad
 |w|=|B'(y_\nu)|/S_\nu                                               \tag{4}
$$
to the unaveraged integral. The bound also holds when $b=0$. The integral is even convex in $w$ and equals $1/(1-w^2)$ for $|w|\le1/2$ by integrating the two triangles. It is at least $1+\tfrac13\min(w^2,1)$ for every $w$.

Denote the part of $J$ inside the neighborhoods by $J_{\rm in}$. Since $\mathbb E b^2=B(y_\nu)^2+\|z\|^2$, (4) gives
$$
 J_{\rm in}\ge \tfrac14\|z\|^2-k^Cq^3+
 k^{-C}\left(\max_\nu B(y_\nu)^2+
          \|z\|^2\max_\nu\min(B'(y_\nu)^2,1)\right).                 \tag{5}
$$
The choice $A=B=0,z=2G$ gives objective at most $1-q^2+k^Cq^3$ by the simple-root expansion of Part B §4. Compare with (5), using $\|z\|^2/4-\langle G,z\rangle=-q^2+\|z-2G\|^2/4$. We obtain (3), since now $\|z\|\ge q$. Also
$$
  \mathcal L(G)=q^2+O(k^C q^3).                                      \tag{6}
$$

This argument works after any fixed polynomial reduction of the neighborhood radius. Choose $\tau=k^{-C_1}$ so small that throughout each such neighborhood $|U'|\ge S_\nu/2$ and $|B'|\le S_\nu/4$. We can do this by the second derivative bounds and (3). Outside the neighborhoods $|U|\ge\kappa$ for some $\kappa=k^{-C_2}$ by the sine formula, small perturbation and separation. On a neighborhood $dU+\theta B+Z$ for $0\le\theta\le1$ has a unique simple root with displacement $O(k^Cq)$ from $x_\nu^*$, and slope magnitude $s_\nu+O(k^C\sqrt q)$. This uses opposite endpoint signs and the bounds at the original root. Additional roots outside the neighborhoods are allowed.

In particular no one of the polynomials defining the signs is identically zero. First variation in every variable is valid by dominated convergence. Thus
$$
 w=\operatorname{sign}(dU+B+Z)
$$
has **all** ordinary moments below $k$ zero, all alternating moments below $m$ zero, exact conditional means $G_p$, and alternating $Q$ moment $1-\mathcal L(G)$. Every polynomial here is evaluated at the continuous time $x$. The statement also holds at the chosen zero solution when $q=0$.

### 4. A relative estimate with a cubic term

Write $G=(G_1,G_2)$ for two disjoint groups of labels, $q=\|G\|$ and $q_i=\|G_i\|$. We claim
$$
 \left|\mathcal L(G)-\mathcal L(G_1)-q_2^2\right|
         \le k^C\big(\sqrt q\,q_2^2+q_1^3 q_2\big).                  \tag{7}
$$
Neither optimization needs any prior smooth dependence of the minimizer.

Here is the local change in the support function. Use the neighborhoods just constructed for a minimizing tuple of norm parameter $q'$ (either $q$ or $q_1$). With $\theta$ as above, add an independent centered sum $Z_2$ with tuple norm at most $k^C q$. On these neighborhoods the integral of the absolute value increases, after averaging the new labels, by
$$
              (1/4+O(k^C\sqrt q))\|z_2\|^2.                         \tag{8}
$$
Indeed, condition on all old labels and $d$. For a scalar shift $v$ of the polynomial its integrated absolute value has second derivative twice the reciprocal root slope magnitude, summed over these intervals. It has polynomially bounded third derivative there. The linear terms average to zero, so (8) follows from Part B (7). The same calculation works on removing an old component, expanding from zero component to its old value. The estimates on the main roots use only $A,B$ and the small sup norm bound on the other components.

Take first a minimizer for the whole data set. Remove $z_2$ from the argument. Off the neighborhoods the change in restoring it is nonnegative by Jensen's inequality. On them apply (8). Thus the minimum in (2) is at least
$$
 1-\mathcal L(G_1)+(1/4-O(k^C\sqrt q))\|z_2\|^2-\langle G_2,z_2\rangle
 \ \ge\ 1-\mathcal L(G_1)-(1+O(k^C\sqrt q))q_2^2 .
$$
This gives the upper bound on the increment of $\mathcal L$.

For the other direction start with a minimizer at $G_1$ and set $z_2=2G_2$. Assume $q_2>0$. Put $\epsilon=k^{C_3}q_2$ with $C_3$ sufficiently large and replace $B$ by $(1-\epsilon)B$. Outside the neighborhoods, $|Z_1+Z_2/\epsilon|\le\kappa\le|U|$. Since
$$
 (1-\epsilon)B+Z_1+Z_2
    =(1-\epsilon)(B+Z_1)+\epsilon(Z_1+Z_2/\epsilon),
$$
the maximum in (2) can only decrease there. This is the reason no assumption on additional roots, including multiple contacts, is necessary.

On the neighborhoods, first compare $B$ to $(1-\epsilon)B$ without adding the labels. By convexity the increase of $J_{\rm in}$ is at most
$$
           \epsilon\big(J_{\rm in}(0)-J_{\rm in}(B)\big)
                   \le k^C\epsilon q_1^3.                          \tag{9}
$$
For the last inequality use (5) at $B$, and the simple-root calculation at zero (with the same $U,Z_1$), which gives $\|z_1\|^2/4+O(k^Cq_1^3)$ there. This step uses the second-order coefficient on both sides. A pointwise estimate on $B$ alone would lose an exponent. Now add $z_2$ by (8) and subtract its data pairing. The total objective increases by at most $-q_2^2+O(k^C(\sqrt q\,q_2^2+q_1^3 q_2))$. This proves (7). When $q_2=0$ Jensen and the zero extension suffice.

### 5. Using this in the length problem

In Part B (3), keep all three strict comparisons between $\gamma,\alpha,\beta$, and keep the range for $\lambda$. Replace the additional condition for unrestricted signs by
$$
                         3\beta-2<\alpha .                         \tag{10}
$$
Use $\mathcal L$ in place of $L$ in Part B (15). The minimizing tuple still has norm at most $k^C X^{\beta-1}$ after division by $s$, by (6) and the trial vectors. The new function is convex in the demands, with minimum zero at zero. It has subgradients given by the minimizing $z$ with polynomial norm bound, by (2) and (3). Thus Part B (17) holds unchanged, using the same scalar monotonicity and Lipschitz bounds, including on the larger trial ball.

In place of Part B (16) we get, for some fixed $\xi>0$, an increment
$$
           (1+O(X^{-\xi}))s^{-2}\sum_{\text{remaining }p}D_p
                      +O(X^{2\alpha-2-\xi}).                       \tag{11}
$$
Apply (7) at the whole minimizer for the lower bound and at a minimizing prefix combined with the individual remaining minima for the upper bound. Use $k^C q_1^3 q_2\le X^{-\xi}q_2^2+k^{2C}X^\xi q_1^6$. The strict inequality in (10) allows $\xi$ small enough, using $q_i\le k^C X^{\beta-1}$. Since every active $B_p\ge X^\alpha$, the additive error is negligible compared with every detecting gap $B_p^2/(pX^2)$ in Part B §10.

For necessity in Part B §6, add $B(x_i)$ to the dual test. Its grid pairing with the word is zero by the actual ordinary moments. Its polynomial sup and variation bounds still give the same grid error. Keep Part B (18) and the integral arithmetic of Part B §7.

For sufficiency in Part B §8 start at the actual extremal continuous sign of §3 here. It satisfies all ordinary moment constraints without a cubic error. Use the $m$ **main** roots of this sign, at fixed parity and active labels, to impose the other binary changes from Part B (22). They are simple and within $k^C q$ of $x_\nu^*$. Their cardinal polynomials of degree less than $m$ still have polynomial sup bounds. To see this even when $B$ has much higher degree, evaluate the old cardinal polynomials of $Q$ at the moved nodes. By Markov's inequality this changes the identity matrix by $O(k^C q)$ per entry, so the inverse has norm at most two. The small displacements leave all other sign changes alone and the conditional mean of every first-order correction is still zero given parity and the active labels. The resulting errors, scaling and margin calculation are unchanged.

For the smoothing argument only a fixed positive proportion of the labels must have time averages bounded away from $\pm1$. Before moving the roots the weighted loss against $dQ$ is $\mathcal L(G)=O(q^2)$ by (6). The measure where $|Q|\le q$ is at most $k^C q$ by the sine formula. Away from this set the mean absolute deviation from $d\,{\rm sign}(Q)$ is $O(q)$ in integral norm by charging the weighted loss. At $q=0$ use that reference itself. Its time mean at every label is zero. After the displacements and scaling, all but an $o(1)$ fraction of the label averages therefore have absolute value at most $1/2$. This gives at least an eighth of the smoothing radius as mean deficit. The factor two loss does not affect the restoration of omitted primes. We obtain the same full inner pass and signs as before at Part B (19).

The remaining selection, steps and count in Part B §§9–10 now apply with (11) here. Let $\beta$ increase to $(2+\alpha)/3$ from below, then $\alpha$ decrease to $u$. This yields (1). Differentiating the squared expression gives the interior maximum at $(5+\sqrt{129})/26$, where $t^2=u(2u-1)<\log 2$ as required.

The unresolved part of this approach concerns very small new signals $q_2$ on the scale of $q_1^3$ or smaller. Estimate (9) does not give relative quadratic control there. The argument does not assert that the true response stops being quadratic.

### 6. Two limits of the method

A direct estimate at a second contact can fail. For $m=2$, $Q=16(x-1/2)^2-1$ and $B=4Q^2(5-Q)/25$, there is tangency at $Q=5/2$. Here $Q-B=Q(5-2Q)^2/25$. With an independent symmetric shift $\pm z$, $0<z\ll1$, the increase of $\mathbb E\max(|Q|,|B\pm z|)$ is at least $z/4$ on $|Q-5/2|\le\sqrt z$. The integrated cost is at least a constant times $z^{3/2}$ by the bounded derivative. The convexity argument avoids expanding there. Thus a quadratic expansion need not hold at an arbitrary contact. This example does not address minimality in (2).

The unpaired cubic effect from Part B also has a discrete counterpart. In the normalized prime problem at $p=7$, order five, parity odd off zero and even at zero, the minimum sum of squares is 42 without reflection and 70 with negative reflection. Every ordinary minimizer has sum of cubes $210$ or $-210$. The program [ordinary.py](checks/ordinary.py) checks this by cyclic division. Every vector of cost at most 70 has its six odd entries in $[-7,7]$, with the even entry fixed by their sum. Thus one cannot simply assume a symmetric distribution of minimizing components in the general prime lemma.

## Part D. Tables with a fixed number of steps

### 1. Statement

Consider the six questions of Part A about signs on $0,\ldots,n-1$ with order at least or exactly $k$ at one. Use the same three symmetry choices, including prescribed sign $(-1)^k$. By a table we mean a union of one-sided **infinite** arithmetic progressions equal to the exact set of yes lengths. We count the progressions as entries and the distinct positive steps separately. Write
$$
      L_K=\sqrt{K\log K/2},\qquad \log m_K\sim L_K
$$
where $m_K$ is the least unrestricted length for order at least $K$ (Paper II [2]). A simultaneous table uses the same step list for all orders $1\le k\le K$ with each entry labeled by its question and order. The size is the total number of entries.

**Theorem D1.** With at most two steps, the least simultaneous size $R_2(K)$ satisfies
$$
 \limsup_{K\to\infty}\frac{\log R_2(K)}{L_K}=2-\sqrt2.               \tag{1}
$$
The same value holds if the only question is the order $K$ itself with prescribed reflection, under either order convention. This permits the steps to be chosen afresh at each $K$.

**Theorem D2.** Fix $0<d_1<\cdots<d_J=1$. Suppose the available steps, which need not all be used, have logarithms $(d_i+o(1))L_K$. The optimal upper limiting size exponent in (1), with this fixed list of limiting exponents, is
$$
 E(d_1,\ldots,d_J)=
 \max\left(d_1,\ \max_{i<J}\left[d_{i+1}-\frac{d_i}{2-d_i d_{i+1}}\right]\right).
                                                                        \tag{2}
$$
The optimum minimizes the limsup over families of actual integer step lists with those limiting exponents. The lower bound applies to each such family and the upper bound uses a particular choice. Size alone does not ensure coverage. For example, an odd step would visit odd lengths, which cannot satisfy the first moment equation of degree zero.

For $J=1$ the second maximum is absent. The upper bound holds simultaneously. The lower bound needs just prescribed reflection at the single order $K$, weak or exact. For $J>2$ the matching assertion is about **fixed limiting step exponents**. We do not interchange optimization and a limsup over $K$ for arbitrary moving lists.

**Theorem D3.** Minimize (2) over these lists and call the answer $e_J$. Write
$$
 a=\sqrt{(5-\sqrt{17})/2},\quad
 c=a-a/(2-a^2),\quad A=\frac{a(6+a^2)}{(2-a^2)^3},\quad
 B=\frac{2}{(2-a^2)^2}.
$$
Then $e_1=1$, $e_2=2-\sqrt2$ and
$$
 e_J=c+\frac{\pi^2 B^2}{A J^2}+o(J^{-2}),                          \tag{3}
$$
where $c=0.23811819\ldots$ is the exponent of Part A. The limits are successive. First $K$ grows at fixed $J$, then $J$ grows.

The proof uses the through-block transfer of Paper VI [3] in the form strengthened by Part A. When an available step is too small to guarantee success on the next visit, begin that progression after the guaranteed jump and account for each earlier success separately with a long step. Only §8 uses Part C.

### 2. The envelope

For $0<t\le1$ let
$$
 G(d,t)=\max(d,2/d-1/t),\qquad
 E_t=\min_i G(d_i,t)-t .
$$
Use $G(d,0)=d$. The continuous minimizing step $d_*(t)$ solves $t=d/(2-d^2)$. It is increasing from zero to one. The two sides of the maximum have opposite monotonicity in $d$. When the continuous optimum is between adjacent values $a_0<b_0$ in the list, compare $2/a_0-1/t$ with $b_0$. They agree at
$$
                          t=\frac{a_0}{2-a_0 b_0}.                  \tag{4}
$$
The increasing expression $2/a_0-1/t-t$ meets the decreasing expression $b_0-t$ there. Before the first crossing of $d_*(t)$ with $d_1$ use $d_1-t$. This proves $\max_t E_t=E$ in (2). Also $E\ge\max_{0\le d\le1} (d-d/(2-d^2))=c$. For $t<1$ we can use a minimizing step strictly above $t$, since $d\le t$ gives $G\ge1/t>1$. We will use this strict inequality to retain the necessary labels.

### 3. Choosing a common list through $K$

For $i<J$ take the step
$$
 D_i=2E_K^{20}\cdot 2^{\lceil10\log_2(2K)\rceil}
          \prod_{2<p\le K^{1/3}}p^{\lfloor\log_p(K^2)\rfloor}
          \prod_{K^{1/3}<p\le d_i L_K}p,                            \tag{5}
$$
where $E_K$ is the power of two denoted by $E$ in Part A at order $K$. Prime products are over primes. For $D_J$ use $2m_K$. The prime number theorem gives the stated limiting exponents. The final step works from **every actual yes** at every order $k\le K$. Place a shortest ordinary word of order at least $K$ on one end, its reversal with the requested sign on the other. The central portion preserves absence of either symmetry when required. For exact order negate both new words together if needed to avoid cancellation.

We give uniform size bounds by subsequences. In what follows a cost is a natural log divided by $L_K$. The factor $K^{O(1)}$ for the number of blocks, groups, orders and flags has vanishing cost. All choices of rays can be understood as existence statements about the optimum with steps (5) and $D_J$. No effective onset is required.

For bounded $k$, each small step in (5) is eventually divisible by $2m_k$, so padding gives a table of cost at most $d_1+o(1)$ (when $J=1$ use the final step). For unbounded $k$, take a subsequence tending to infinity. The tail of Part A §4 is covered by the first step, taking the first eligible point in each residue after the tail cutoff. The first step is divisible by the least binary power above $k$. Use the remaining dyadic blocks $[X,2X)$ of Part A, discarding the blocks ruled out there. Pass to limits
$$
     L_k/L_K\to w,\qquad L_k/\log X\to t,\qquad 0\le w,t\le1 .
$$
Write $E_k$ for the analogous precision at order $k$. Use prices $B_p=p^{k/(p-1)}$ and the definition of large primes at **order $k$**. Use $Y_0$ from Part A at this same order.

Suppose first $t<1$. Choose a small $\eta>0$ with $r=t^2\eta/(1-\eta t)<\eta$ and take the cap $C_0$ dyadic just below or equal to $Xe^{-\eta L_k}$. It exceeds $Y_0$ eventually. Use precisely the grouping of Part A §7. Require all large primes with $B_p>2X$. Among the primes with $Y_0\le B_p\le C_0$ group by the highest price $B_*$ of a missing prime, or none. Force all prices above that one in the band, or the whole band in the none group. Denote the resulting product of required primes by $F$. For a group with a missing prime pass to a further subsequence where $\log B_*/L_k\to b\in[1,\infty]$. Put
$$
                   \tau=w/b .
$$
For the none group put $\tau=w$. In either case
$$
        wt\le\tau\le w,\qquad \log F/L_K\to\tau-wr .                \tag{6}
$$
If $t=1$ use just one group with $F$ the forced product above $2X$, put $\tau=w$, and use (6) with $r=0$. These counts follow directly from Part A (5). In all cases the largest prime used by $F$ is at most $(\tau+o(1))L_K$. This assertion includes $w=0$, since every such prime is at most $(1+o(1))L_k$.

When $\tau=1$ take $D_J$. Otherwise choose $d_i>\tau$ minimizing $G(d_i,\tau)$. If $i=J$, cover by the first **actual** yes in each residue modulo $D_J$ within the group and block, using the final step indefinitely. There are at most $D_J/\gcd(D_J,F)$ such residues. Every odd prime below $(1-\epsilon)L_K$ divides $m_K$ eventually for each fixed $\epsilon>0$, by the missing-prime bound in Part A. Hence $\log\gcd(D_J,F)=\log F+o(L_K)$ by the prime number theorem. The cost is at most $1-\tau+wr+o(1)$ as required.

### 4. Paying for the initial interval

Suppose $i<J$, and put $d=d_i$. The relevant product $F$ divides $D_i$. If $d>w$, take the plain cutoff $\min(Y_0,X)$ at order $k$. Its short period $W$ in Part A divides $D_i/2$, and the half step is large enough for the direct transfer of Part A §5. Indeed all the large primes in the period are at most $(1+o(1))L_k$, and both the period and this cutoff have cost $w+o(1)$. The small-base powers are covered by (5). Start a ray in each residue with its first actual yes in the block and group. The cost is at most $d-\tau+wr+o(1)$.

In the remaining case $\tau<d\le w$ we have $t<1$ and there is a highest missing price. Take a dyadic $Y$ with
$$
       \log Y/L_K\to w^2/d
$$
just large enough to keep all retained large primes at or below $d L_K$. More explicitly, take the next strictly larger dyadic value above the price at the first prime above $d L_K$. The displayed limit follows from $k\log k/2=L_k^2$ and the prime number theorem. Thus $E_k\le Y\le X$ eventually and $\log Y/L_k\to w/d<b$, with $w/d<1/t$ if $t>0$. We have $W(Y)\mid D_i/(2E_K^{20})$ by (5), using $W$ at order $k$. For $J_0$ in Part A (10) take the two-band product from Part A §7, of cost $wr+o(1)$.

We can and do choose $\eta$ so small that $w/d+r<b$ for the selected group. To avoid any dependence of earlier choices on a later subsequence, observe that every $d_i<1$ can minimize $G(d_i,\tau)$ only if $\tau\le d_i/(2-d_i)$ by comparison with the last step. Thus $w/d_i\ge1$ in the case at hand and $b-w/d_i\ge (w/d_i)(1-d_i)\ge1-d_i$ if $b$ is finite. A fixed sufficiently small $\eta$ for this finite list works for every group. The second requirement $E_k^{10}J_0 B_*\le X$ follows from the cap and $r<\eta$. The first two inequalities in Part A (10) now hold. Consequently at any later point in the same progression at distance at least
$$
        H=2 E_k^{20}\max\{W(Y),Y^2J_0^2/X\}
$$
from an outer pass, exact attainment in the applicable class is guaranteed. This statement continues past the block and into the tail.

Take the first actual yes in each residue modulo $D_i$ in the group and block, if any. From the first point on its progression at distance at least $H$, use **one ray** of step $D_i$. From each actual yes in the preceding interval start a ray with the long step $D_J$. These starts need not have the same residue modulo $D_J$. The number of entries is at most
$$
               (D_i/F)(2+H/D_i).
$$
The cost is at most
$$
 \max\{d,2w^2/d-w/t+2wr\}-\tau+wr+o(1)
      \ \le\ G(d,\tau)-\tau+3wr+o(1).                              \tag{7}
$$
Here $w/t=\infty$ when $t=0$ in this case. For the inequality use $wt\le\tau$ and $w\le1$ on the positive part of $w^2(2/d-1/\tau)$. When $t=0$ the term with $1/t$ is discarded.

This proves the upper bound. More formally, take any sequence violating it by a fixed positive amount. Pass to a worst order and block and limits $w,t$, then choose $\eta$ small enough for the label inequality and for $3r$ to cost less than that violation. Pass to a worst group, then the limit used in (6). The displayed constructions contradict the violation. All upper bounds permit all six questions together. The same choices (5) and $D_J$ work without adjusting the steps to individual blocks.

### 5. A whole interval of starts per pattern

We give the lower argument in a form that also handles lists in which a gap between limiting step sizes has been identified on a particular sequence of orders. Use Part B §§2–10. Write $L=L_k$. Choose $0<t<\sqrt{\log 2}$ and $0<a_0<b_0\le1$ related as in (4). Put
$$
     \alpha_0=t/a_0=1/(2-a_0 b_0),\qquad (2\alpha_0-1)/t=b_0 .
$$
Then $\alpha_0>u$, where $t^2=u(2u-1)$, since $\alpha_0(2\alpha_0-1)=t^2 b_0/a_0$. Choose $\alpha$ slightly **below** $\alpha_0$, $\gamma$ strictly between $u$ and $\alpha$, and choose $\lambda$ very close to $t b_0$ with
$$
 \max(t^2/\gamma,2\gamma-1,t a_0)<\lambda<2\alpha-1 .              \tag{8}
$$
Choose $\alpha<\beta<1$ close to one for prescribed reflection. Take the orders $k$ of Part B (4) and $K=k$. In particular $L/\log X\to t$ along these orders.

Keep **all** selected lengths for each good pattern with Part B (19). There are at least $X^{\lambda-t^2/\gamma-o(1)}$ per pattern. Indeed Part B (17) gives an interval of length at least $X^\lambda/k^C$ between its two comparison levels, and the spacing is $X^{t^2/\gamma+o(1)}$. Multiplying by the number of patterns gives at least
$$
       \exp\left[\left(\lambda/t-t/\gamma+t/\alpha-t/\beta-o(1)\right)L\right]
                                                                        \tag{9}
$$
different actual exact lengths. In taking limits below let $\gamma\uparrow\alpha_0$, $\alpha\uparrow\alpha_0$, $\lambda\to t b_0$ and $\beta\uparrow1$. The exponent then tends to $b_0-t$.

A sound infinite ray through even one selected length must have step $h$ satisfying
$$
             \log h/L\ \ge\ \min(t/\alpha,(2\alpha-1)/t)-o(1).      \tag{10}
$$
To prove it, if $h$ changes an active residue, use Part B (24) at the highest changed price. Its proof only requires Part B (19) at the starting length. If the step preserves them all, it is divisible by all active primes. We can assume $h\le X^{2\alpha-1}$, since otherwise the bound already holds. Advance $2T$ steps. The new length is again in Part B (5) with the same dyadic condition. The mismatch estimate following Part B (8) shows that at every large odd prime of price at least $X^{\beta+\epsilon}$ the sum at each primitive root has magnitude at most $X^{\beta+o(1)}$. Indeed there are only polynomially many residue classes, the alternating reference has polynomially bounded sums on each, and the total changes are $X^{\beta+o(1)}$. The missing-prime norm obstruction implies divisibility at the new length, for every fixed $\epsilon>0$. The old length was divisible by all these primes by the selection rule. Thus they divide $h$. Together with the active primes they give cost at least $t/(\beta+\epsilon)+t/\alpha-t/\beta-o(1)$ by Part A (5). Let $\epsilon$ decrease to zero. This proves (10).

There are also few selected lengths per large-step ray. If a changed active residue exists, take the highest changed price $B_p$. By Part B (16)–(17) and Part B (19) all the selected lengths on the ray lie within $k^C B_p^2/X$ of one another, since the higher residues agree. Dividing by Part B (24) gives at most $\exp(o(L))$ entries even with the whole intervals allowed. If all active residues agree, Part B (17) and Part B (19) place the selected lengths on the ray within $2X^\lambda$. Thus any step with $\log h/L\ge b_0-o(1)$ covers at most
$$
                    \exp\big((\max(0,\lambda/t-b_0)+o(1))L\big)    \tag{11}
$$
selected lengths. These bounds concern the entire intervals of admissible starts.

### 6. Matching the bounds

For Theorem D2 the infinite tail of multiples of the binary divisor alone needs $\exp((d_1-o(1))L_K)$ entries. Indeed each ray has density at most $\exp((-d_1+o(1))L_K)$, and the prescribed length set has density at least $1/(2K)$ by Part A §4. If the maximum in (2) is larger, take an adjacent pair $a_0=d_i,b_0=d_{i+1}$ attaining it. The crossing $t$ in (4) satisfies $t\le1-c<\sqrt{\log 2}$ by §2. Use §5. Both terms in the minimum in (10) are strictly larger than $a_0$ when $\alpha$ is sufficiently close to $\alpha_0$ from below. Thus every selected length must use a step of limiting cost at least $b_0$. Divide (9) by (11) and take the stated parameter limits. This proves the matching exponent $b_0-t$ for the limsup.

For two steps the expression in (2) is $\max(a_0,1-a_0/(2-a_0))$ at $b_0=1$, minimized at $a_0=2-\sqrt2$. Now allow **arbitrary moving steps**. Use just the sequence of orders from §5 at this pair, so $t=\sqrt2-1$. At each such order the least length in the prescribed class is $m_K^{1+o(1)}$ for both conventions. For example, the common arithmetic lower bound and the reflected exact attainment of Paper II [2] give this immediately. Equivalently, one can use the direct construction below.

Any ray covering that least length has step of cost at least $1-o(1)$. If the step does not exceed the length, compare the first and next lengths and use the product of primes priced above twice the first length as in Part A §9. For a table of cost less than $2-\sqrt2$ by a fixed amount, the tail density forces a step of cost at most $2-\sqrt2$ by at least half that amount eventually. There are at most two steps, so (10) rules out this small one at every selected length, leaving only the step of cost at least $1-o(1)$. The same division of (9) by (11) gives a contradiction along this sequence. This proves (1).

Here is a direct alternative justifying the required least-length equivalent. For any fixed $\epsilon>0$ take $n$ near $\exp((1+\epsilon)L_K)$ divisible by twice the small-base and binary part of (5), and by all large primes with price at least $\exp((1+\epsilon/2)L_K)$. The product costs $1/(1+\epsilon/2)+o(1)$ by Part A (5), so rounding up costs a negligible fraction. Binary multiplicities and all forced odd multiplicities fit. Use zero components at primes with all retained powers dividing $n$, including two (use the full binary multiplicity). At missing primes the evaluations in Part A §5 have total normalized cost $\le K^C\exp(-\epsilon L_K/2)$. The full Gram estimate corrects zero means to these data with cost $o(1)$, giving the inner pass. This works under both flags. Then let $\epsilon$ decrease.

### 7. Optimizing the list

Put $q(x,y)=y-x/(2-xy)$ and $h(x)=q(x,x)$. On $0\le x\le y\le1$ the first function is decreasing in $x$ and increasing in $y$, strictly except for a zero derivative at the corner in the second variable. The second has a unique interior maximum $c$ at $a$ and $h''(a)=-2A$. Also $\partial_y q(a,a)=B$.

For a proposed cost $e>c$ start at $x=e$ (stop at one) and repeatedly take the largest $y\le1$ with $q(x,y)\le e$. This makes the greatest possible progress at each step by both monotonicities. It reaches one in finitely many steps since the gap $e-h(x)$ is uniformly positive and $\partial_y q\le1$. At $e=c$ the iteration from $c<a$ never reaches $a$, by strict monotonicity and $q(a,a)=c$. The minimum over lists exists by compactness when equality of adjacent steps and zero are temporarily allowed. Delete repetitions or a zero and insert extra distinct interior values, which cannot increase the maximum, so the infimum is attained with the required strict list.

Let $e=c+\xi$ and let $J(e)$ count the entries used by the greedy procedure. We claim
$$
             \sqrt{\xi}\,J(c+\xi)\ \longrightarrow\ \pi B/\sqrt A. \tag{12}
$$
Off a fixed neighborhood of $a$ the count is bounded independently of $\xi$ by the positive gap. Inside a sufficiently small radius $\delta$ and for $\xi\ll\delta^2$, steps obey
$$
 y-x=\frac{\xi+A(x-a)^2}{B}\,(1+O(\delta)).
$$
Indeed the limiting map at $a$ fixes $a$, the partial derivative $\partial_y q$ stays bounded below nearby, and Taylor's formula and the mean value theorem give the estimate. The denominator $\xi+A(s-a)^2$ changes by a factor $1+O(\delta)$ throughout each such step. The first step entering this neighborhood cannot skip more than $O(\delta^2)$ of it, by comparison with the step starting at $a-\delta$ and monotonicity of the map. The final overshoot is of the same order. Integrating $B/(\xi+A(s-a)^2)$ across the steps now gives (12), first taking $\xi\downarrow0$, then $\delta\downarrow0$. Monotonicity and inversion give (3), including the constant.

### 8. Without prescribed reflection

The upper construction still applies. For comparison, an adaptive two-step table for just the unrestricted question or just the neither-reflection question has upper limiting size exponent at least
$$
                        \frac{5-\sqrt{15}}{2} .
$$
Use Part C and take $b_0=1$. At the crossing $t=a_0/(2-a_0)$ the limiting $\alpha_0=(1+t)/2$. For the ordinary comparison use $\beta$ approaching $(2+\alpha_0)/3$ from below, respecting the strict inequality in Part C throughout. The exponent in (9) now approaches $1-6t/(5+t)$. All uses of Part B (16) in (10)–(11) allow the additive error of Part C (11), since it is smaller than the price gap. The large step is still forced, using the alternative least-length proof of §6. The tail still forces the small step. Equating $a_0=1-6t/(5+t)$ reduces to $2a_0^2-10a_0+5=0$ and gives the smaller root. This is only a lower estimate for these two classes.

## Part E. All orders through a length cutoff

### 1. Statement

For integers $H\ge 6$ and $k\ge1$ let $R(k,H)$ be the minimum number of finite arithmetic progressions with union **exactly** the feasible lengths in $[1,H]$. Empty lists, singletons, overlaps and arbitrary positive integer steps are allowed. The length-$n$ word has signs on $0,\ldots,n-1$. Use either order at least $k$ at one or order exactly $k$, and one of three flags. The flags allow unrestricted signs, require reflection with sign $(-1)^k$, or exclude both reflections. Unlike Part D, there is no restriction on the list of steps. Set
$$
     R_*(H)=\max_{k\ge1} R(k,H),\qquad \rho(H)=\log R_*(H)/\log H.
$$

The lower cutoff ensures that the logarithms are defined for all flags, including for the tagged sum below. The word $++--+-$ has sum zero, first moment $-5$ and neither reflection. At lengths two and four every balanced word has a reflection. For unrestricted and prescribed reflection one can already use $+-$.

**Theorem E1.** For either order convention with the prescribed reflection,
$$
        \limsup_{H\to\infty}\rho(H)=1/8,\qquad
        \liminf_{H\to\infty}\rho(H)\ge25/294.                       \tag{1}
$$
Under either other flag with either order convention,
$$
 22-4\sqrt{30}\ \le\ \limsup_{H\to\infty}\rho(H)\ \le\ 1/8,
 \qquad \liminf_{H\to\infty}\rho(H)\ge5/84 .                       \tag{2}
$$
The lower constant on the limsup in (2) is about $0.0910977$. The same bounds hold if we count all the progressions through the cutoff, each tagged with its order, by using $\sum_k R(k,H)$ in place of the maximum. A table for all six questions together has (1).

Paper VI [3] bounds the number of possible disagreements between two arithmetic tests by $H^{1/8+o(1)}$. Here (1) finds the same exponent for an optimal progression description of the **answers**. We do not obtain a lower bound for disagreements or for the complexity of other arithmetic tests.

### 2. Upper bound

The least unrestricted length has log asymptotic to $\ell=\sqrt{k\log k/2}$ by Paper II [2]. Thus $k=O((\log H)^2)$ suffices. For bounded orders the usual padding gives a bounded number of rays. Intersect them with the cutoff. For growing orders use Part A §4 for the final ray and the construction of Part A §§7–9 within each remaining dyadic block $[X,2X)$, clipped to $H$. There are only polynomially many blocks in $\log H$.

We optimize for the **number of residues in the individual block**, without the global step objective of Part A (15). Pass to any subsequence with a feasible block and $\ell/\log X\to t\in[0,1]$. Write $u\in[1/2,1]$ for the solution of $t^2=u(2u-1)$. For $0<t<1$, the choices of Part A §8, using a fixed arbitrarily small cap parameter $\eta$, give upper limiting log count divided by $\ell$ at most
$$
                   t/u-t+O(\eta).
$$
Here put $b_*=\lim\log B_*/\ell$ for the highest missing price in the band, after passage to a subsequence. The group with no missing price and the groups with $b_*\le u/t$ cost just $O(\eta)$. For $b_*>u/t$ use $t/u-1/b_*+O(\eta)\le t/u-t+O(\eta)$ by $b_*\le1/t$. The minimum over choices satisfies the limit with $\eta$ removed. The endpoint arguments there give zero at $t=0,1$. Each residue needs at most one progression. Dividing by $\log X$ instead gives the bound
$$
   g(u)=t^2(1/u-1)=(1-u)(2u-1)=1/8-2(u-3/4)^2 .                  \tag{3}
$$
Since $X\le H$, taking a worst order and block proves the upper bound also for the sum.

### 3. Lower bound along sequences

Use the construction in Part B at a fixed $u$ with $1/2<u<1$ and $t^2=u(2u-1)<\log 2$. Take $H=\lfloor 2X\rfloor$ with $X$ from Part B (4). The selected lengths are in $[1,H]$. They admit exact signs of the required kind. In the lower argument the progression may end within the block. Indeed Part B §10 already uses the first selected length on the progression, and counts the entire remaining tail directly if the required advance is unavailable. Thus the same lower count applies. Under prescribed reflection, Part B (23) and $\ell/\log H\to t$ give $g(u)$ on taking parameters to their limits. Use $u=3/4$.

For unrestricted signs and for neither reflection use the comparison of Part C §5. The limiting exponent is now $2g(u)/(2+u)$, with maximum $22-4\sqrt{30}$ at $u=(\sqrt{30}-4)/2$. Both maximizers satisfy the strict condition on $t$. This proves the limsup assertions.

We next show that lengths forcing high complexity cannot be too far apart in logarithmic scale. The dyadic choice of derivative degree in Part B alone would give a coarser spacing.

### 4. Additional derivative degrees

Take $b\in\{1,3,5\}$, $m=b2^a$, $r=m+1$, $T=2^v$, $a,v\to\infty$. For the number $s_2(m)$ of ones in binary put
$$
  D(m)=\sum_{g=1,2,4,\ldots}g\lfloor m/g\rfloor,\quad
  k=T-1-D(m),\quad X^r=4^m m!\,2^{k+m-s_2(m)},\quad M=\log X .      \tag{4}
$$
Suppose $k\sim T$, $m=o(M)$, $\ell/M\to t$ with $0<t^2<\log 2$, and $m\log m/M\to t^2\log 2$. As before require $n\equiv T\bmod 2T$ near $X$. Set
$$
       \nu_1=1/2,\qquad \nu_3=3/4,\qquad \nu_5=5/8 .
$$
We claim that the lower exponents divided by $M$, in any cutoff containing $[X,2X]$, are at least
$$
       t^2(1/B-1),\qquad \frac{2}{2+B}\,t^2(1/B-1),
       \qquad B=\max(u,\nu_b),                                    \tag{5}
$$
respectively for prescribed and other flags.

Modify Part B as follows. Use constants
$$
     B<\gamma<\alpha<\beta<1,\qquad
     \max(t^2/\gamma,2\gamma-1)<\lambda<2\alpha-1 .                \tag{6}
$$
Under either other flag also impose $3\beta-2<\alpha$ from Part C. The binary multiplicity at each order $2g$ used in Part B §3 is now $j=\lfloor m/g\rfloor$. Indeed the log difference there is
$$
 k\log 2-g\log(n^j/j!)=(r-gj)M-\log m!+g\log j!
                              -(3m-s_2(m))\log 2+o(1).
$$
It is positive by $r-gj\ge1$ and the hypothesis on $m\log m/M$. On increasing $j$ by one, $r-g(j+1)\le0$, and $g\log((j+1)!)\le\log m!+m$ by $gj\le m$ and $\log(1+j)\le j$. Thus the next comparison fails. This proof includes $j=0$ and is uniform in Part B (5) over retained dyadic labels. All positive multiplicities are on retained orders, since $k\log 2/m\sim M$ by (4) and $\log E=o(M)$ in Part A.

Their binary charge is $D(m)$, which is even. They again exhaust the allowed multiplicity with $k$ at one modulo two. Since $\sum_{g=2,4,\ldots}\lfloor m/g\rfloor=m-s_2(m)$, the alternating moment of degree $m$ is an odd multiple of $m!\,2^{k+m-s_2(m)}$. Thus (4) gives exactly Part B (8), and $k$ is still odd. The near-extremal derivative argument there, continuous comparisons, residue costs, spacing and prescribed parity at $-1$ are unchanged.

For the other binary orders use Part B (20) with $j$ in place of its multiplicity. The extra exponent beyond $k/g$ is $O((m/g)\log(2g)+\log k)=o(M)$. Using $(j!)^g\le m!$, their normalized sizes are at most
$$
    \frac{j!\,2^{e_g}}{n^{j+1}} \le X^{-1+\eta_g+o(1)},\qquad
    \eta_g=\frac{1+(m\bmod g)}{g}.
$$
Indeed $(k\log 2+\log m!)/g\le (m+1)M/g$ in (4). For $2\le g\le 2^a$, $\eta_g=1/g$. For $g=2^{a+i}$ with $i>0$ its main term is $(b\bmod 2^i)/2^i$, at most $\nu_b$. So the changes of the roots in Part B §8 cost $X^{\nu_b-1+o(1)}$, also after conversion to Legendre coordinates. All required degrees there are below $m$. The linear correction still averages to zero on all rows using only parity, and the quadratic error $X^{2\nu_b-2+o(1)}$ is negligible relative to $X^{\lambda-1}$ by (6). The same change works at the main roots in Part C. All subsequent scaling, smoothing and recovery estimates use only that the normalized extra targets tend to zero by a power and the errors fit this margin.

Thus Part B §§9–10 yield $t^2(1/\alpha-1/\beta)$ in units of $M$. Take $\beta$ up to one or $(2+\alpha)/3$ respectively, then $\alpha$ down to $B$ to obtain (5). As usual choose fixed parameters before the limit in the integer sequence.

### 5. Selecting an order for every cutoff

Given $H\to\infty$ put $L=\log H$ and choose the largest
$$
       P=2^d(\log 2)/b\le L-4\log L,\qquad b\in\{1,3,5\}.
$$
Within a doubling interval the multipliers are $1,4/3,8/5,2$ in order. Consequently $P/L$ is at least $3/4,5/6,4/5$, respectively, up to $o(1)$. Write
$$
 w=(\sqrt{33}-3)/4,\qquad
 A_1=A_5=2w(2w-1),\qquad A_3=30/49 .
$$
Choose $v$ largest with $2^v v\log 2/(2P^2)\le A_b$ and set $a=v-d$. We have
$$
     v\log 2\sim2\log P,\quad T\asymp P^2/\log P,\quad
     m=T\log 2/P\asymp P/\log P.
$$
Since $D(m)=m\log_2 m+O(m)$ by summing the rounding errors, $k\sim T$ and (4) gives
$$
            M=P-P/(m+1)+O(1).
$$
This uses $\log m!=m\log m+O(m)$. In particular $2X\le H$ eventually. On any subsequence with $b$ fixed and $\ell/M\to t$, we have $A_b/2\le t^2\le A_b<\log 2$ by maximality of $v$. Also $m\log m/M\sim T(\log 2)(\log P)/P^2\to t^2\log 2$. All scale assumptions in §4 hold.

For $b=1,5$ the interval for $u$ is $[w,3/2-w]$ since $(3/2-w)(2-2w)=A_1$. Thus $B=u$ and $g(u)\ge g(w)$. After multiplying by $M/L$ the first exponent in (5) is at least $3g(w)/4-o(1)>25/294$ eventually. For $b=3$ we have $15/49\le t^2\le30/49$ and $u\le6/7$. While $u\le3/4$ use $t^2/3\ge5/49$, and thereafter use $g(u)\ge g(6/7)=5/49$. Multiplying by $5/6$ gives $25/294$. For every choice of $b$, $B\le6/7$, so the second exponent in (5) retains a factor at least $7/10$, giving $5/84$. The subsequence argument proves both liminf bounds. At each cutoff the same order works for the six lower estimates.

These arguments use existence and obstruction for lengths. They do not give an effective onset or an efficient way to recover the finite list.

## Part F. Computing a partial table

Use all six questions of Part A §1. We now compute rays and unresolved points without enumerating the signs at those points. We give deterministic bounds in bit operations. Part G will improve the running time of the following algorithm.

**Theorem F1.** There is an algorithm of $2^{O(k)}$ bit cost which, for every sufficiently large order $k$, gives six tables on **all lengths**. They have the following form, with
$$
     \ell=\sqrt{k\log k/2},\qquad
     c=\max_{1/2\le u\le1}(1-u)\sqrt{(2u-1)/u}=0.23811819\ldots .
$$

* Each table gives a union of arithmetic rays of definite yes answers. It identifies individual undecided lengths. All remaining lengths are definite no answers.
* The combined number of rays and individual lengths is at most $\exp((c+o(1))\ell)$. Steps are at most $\exp((1+o(1))\ell)$, starts and undecided lengths have $O(k)$ bits. A first point may be undecided even when all later points are proved. Filling in that point when appropriate still gives a ray.
* Through a cutoff $Z$ the computation for **every** $k\ge1$ together can use $2^{O(\log^2 Z/\log\log Z)}$ bit operations. It gives at most $Z^{1/8+o(1)}$ tagged progressions and individual exceptions. For this statement the answers are correct at all sufficiently large **lengths**. There is no effective onset.

In particular, at each sufficiently large length through the cutoff outside the exceptional set, one can read off the maximum order and all attainable exact orders. For the least length or a threshold at a given order we get lower and upper tables, with a specific list of points that can affect the answer. The assertion about a prescribed sign concerns existence of some such word. No conclusion that all shortest words have that symmetry follows.

The counts and transfers use Parts A and E. The computational point is to replace the full outer test by a shorter one **on a product**, using the period selected for that residue. At large primes the admissible label lists have only exponentially many distinct multisets in the prime, even if the number of ordered lists is much larger. One can try these multisets independently and still enforce the original congruences and reversal exactly. The cost proof uses classical mixed integer programming on the remaining small bases only.

### 1. Choosing the short list

Use Part A §§2–8, writing $B_q=p^{k/\phi(q)}$ at $q=p^j$, $U=2^{2k}$ and $E=2^{\lceil(k^2\lceil\log_2(2k)\rceil)^{1/4}\rceil}$. The length blocks are $X\le n<2X$, $E^{100}\le X<U$, with $X$ dyadic. Keep the exclusion and final ray from Part A §§2,4. Inside the blocks use Part A §7's partition into groups and then residues. A group uses some $E\le Y\le X$. Its list $\mathcal D_Y$ keeps all small-base powers of price $B_q\ge E$ ($p\le k^{1/3}$) and all large primes with $B_p\ge Y$. Write $V_Y=\prod_{q\in\mathcal D_Y}\Phi_q$, $J=\operatorname{lcm}\mathcal D_Y$ and $W=W(Y)$ as in Part A §5. In particular $J\mid W$.

Make two specifications for the finite minimization of Part A §7.

1. Require $Y^2\ge Y_0$, where $Y_0$ is its plain optimizing price. This costs nothing asymptotically. In Part A §8 $\log Y_0\sim\ell$, the plain choice has $\log Y\ge(1-o(1))\ell$, and all the displayed comparison sequences have $\liminf\log Y/\ell\ge1-2\eta$ for arbitrarily small fixed $\eta$.
2. Minimize over options the worst ratio across groups of step to $Y_0$, of $\mathrm{step}/F$ to $Y_0^{c_k}$ and of $\mathrm{step}/F$ to $X^{1/8}$, where $F$ is the group's forced divisor and $c_k$ is the upward approximation in Part A (15). Use the largest of the three ratios, breaking ties in a fixed order. They are compared by integer powers. As in Part A, within a group of a given option choose the smallest available step under the price restriction.

The resulting worst ratio is $\exp(o(\ell))$ or smaller. Indeed the **same comparison choices** in Part A §8 have limiting upper log step divided by $\ell$ at most $1+O(\eta)$ and log residue count divided by $\ell$ at most $c+O(\eta)$. By Part E §2 the last log count divided by $\log X$ is at most $1/8+O(\eta)$ on each convergent subsequence with $\ell/\log X$ tending to a positive number. On subsequences with limit zero the last ratio in item 2 is already smaller than one. This proves the claimed bound by letting $\eta$ decrease after taking limits. These comparisons use only the forced-divisor exclusion on the block, since it alone implies $\log X\ge(1-o(1))\ell$.

There are polynomially many blocks, options per block, groups per option and dyadic prices. Constructing the chosen progressions, including enumeration of the surviving residues as multiples of $F$, takes $\exp(O(\ell))$ time. If elementary parameter checks such as existence of an allowed option fail at a small input one may return an undecided indicator there.

### 2. A product test at the starting length

At an eligible $n$ in a group take $P_n$ as in Part A (3), and set $y=n+J$. Use the integer conditions of Part A §2 with modulus $V_Y$ instead of $V$. Namely require $P_n\mid U_n$ modulo two, and
$$
 G\equiv U_n/P_n\bmod(2,V_Y),\qquad
 z^{n-1-\deg P_n}G(1/z)=G\bmod V_Y
                         \quad\text{in the paired test only}.           \tag{1}
$$
Here $z$ is the polynomial variable. Every order with $b_q(n)>0$ is retained. Use independent uniform time $t$ in $[0,1]$ and residue $r$ modulo $J$. Ask for a real function $f(t,r)$, $|f|\le1$, constant on each of $y$ equal time cells per residue, with
$$
 \begin{split}
 \mathbb E f t^i&=0\qquad(0\le i<k),\\
 \mathbb E f\zeta^r t^i&=y^{-1-i}M_i(P_nG,\zeta)
            \qquad(0\le i\le b_q(n),\ q\in\mathcal D_Y),                \tag{2}
 \end{split}
$$
using every primitive root $\zeta$ of the indicated order, and $M_i(A,\zeta)=((z\,d/dz)^iA)(\zeta)$. Neither $f$ nor the order of its time cells is required to obey a reversal law.

**Lemma F2.** A word of at least the requested order gives a pass for its flag. A pass at $n$ gives an exact-order word in the corresponding class at every later point of the **infinite ray** selected in §1. The unrestricted test gives exact order with both reflections excluded there.

**Proof.** Necessity of (1) follows from Part A §2 by projection. For $0\le j<n$, put the sign at site $j$ on the interval $[j/y,(j+J)/y)$ of residue $j\bmod J$, using zero elsewhere. These intervals are disjoint for fixed residue and use whole time cells. For a fixed $i$, integrating and multiplying by $y^{i+1}$ weights the sign by
$$
          \frac{(j+J)^{i+1}-j^{i+1}}{J(i+1)}\zeta^j.
$$
After the phase this is a monic polynomial in $j$ of degree $i$. The lower moments vanish, and the prescribed top moments of the sign word agree with the remainder. This gives (2).

Write the new length as $N=n+2h$ and first suppose $N\le U$. Use the direct or variation option of Part A §§5–7. Thus $W\mid h$ and $h\ge E^{10}W$. Pass to $P_N$ and the short class
$$
                 z^h(P_n/P_N)G\bmod V_Y .
$$
The integer tests and reflection grade are preserved by exactly the argument of Part A §5. Orders at which the multiplicity decreased simply have a shorter list of zero moments. At the others the top target gains a factor $\zeta^h$ before normalization. Translate the residues by $h$, then compress time centrally to length $y/N$. This gives the correct normalized targets with $N$ in place of $y$, since $N-y=2h-J\ge h$.

We prove the margin needed on this product. Write $a=(N-y)/(2N)\ge h/(2N)$ and let $w$ be the compressed function, zero outside $[a,1-a]$. Consider any real functional on the moment coordinates, with
$$
 D(t,r)=\sum_\zeta\zeta^r Q_\zeta(t),\qquad \mathbb E|D|=1,
 \qquad \eta=\mathbb E(|D|-wD).
$$
Include the root one. The polynomials have the degree limits in (2), and we use conjugate coefficients to give real values. If $\eta<a/4$, then
$$
       \tfrac12\le 1-\eta-\eta/a\le \mathbb E(wD/t)
                     \le\log(1/a)\sum_\zeta |Q_\zeta(0)|.
$$
The occupied interval contains at least $1-\eta$ of the absolute mass, with loss after division by $t$ at most $\eta/a$. For the last inequality, subtract the constant of each polynomial before dividing. The resulting lower-degree terms pair to zero because all the corresponding lower targets vanish.

On $[0,a]$ the absolute mass is at most $\eta$. Character orthogonality in $r$ extracts each $Q_\zeta$, so $\int_0^1|Q_\zeta(at)|\,dt\le\eta/a$. Expanding in orthonormal shifted Legendre polynomials [10] of sup norm at most $\sqrt{2k+1}$ gives $\sum_\zeta |Q_\zeta(0)|\le k^{O(1)}\eta/a$. There are only polynomially many coefficients and $\log(1/a)\le\log(2N)=O(k)$. This gives $\eta\ge h/(Nk^{C_1})$ for an absolute $C_1$, also if $\eta\ge a/4$.

The $L^\infty$ unit ball of real functions has compact convex moment image by weak-star compactness, since every row is integrable. Each normalized functional has supremum one there, attained by its sign. Separation therefore gives the same moments with sup norm at most $1-\lambda$, where $\lambda=h/(Nk^{C_1})$ for the same $C_1$. The new representative need only be measurable. This replaces the step leading to Part A (11) and the subsequent grid conversion. The starting moment errors on the product are now zero.

Continue with Part A §5 from its product function, including averaging out large primes dividing $N$. The direct case pays $k^{O(1)}Y/N=o(\lambda)$. For the variation case all three inequalities of Part A (10) hold, divisibility at retained primes is unchanged, and the degree-zero lower bound $B_*/N$ at the selected prime holds by (1) at $N$. Thus Part A §6 gives its alternative between dropping a further prime and smoothing in time. The $W/N$ return errors and the quadratic smoothing cost have the same strict slack as there. This gives the full inner test at $N$ and the exact conclusions by Part A §3. For $N>U$ the binary condition is preserved, so Part A §4 applies. This proves the lemma.

### 3. Large primes by multiplicities

Fix a large prime $p$ on the short list. If $p\mid n$, impose $G=0$ on this component. This is free. At primitive $p$-th roots modulo two the multiplicity in $U_n$ is at least $k+1$, and $b_p(n)\le k$. Average out this prime in (2), keeping the ordinary moments and those at all other primes. All conditions on the other components of $G$ are independent by integral Chinese remaindering. This also handles every $p$ on this list with $b_p(n)>0$, since it forces $p\mid n$.

For $p\nmid n$ we therefore have just degree zero. Put
$$
      D_p=p^{\lfloor(k-1)/(p-1)\rfloor},\qquad
      S=P_nG\bmod(z^p-1),\qquad S_j=D_p a_j.
$$
Their sum is zero. To see the asserted coefficient divisibility, use $x=1-z$, assigning weight one to $x$ and $p-1$ to a factor $p$. All terms of $P_nG$ have weight at least $k$. The identity $(1-x)^p=1$ eliminates $x^p$ without lowering weight because the intermediate binomial coefficients are divisible by $p$. Each surviving degree is at most $p-1$, so every coefficient is divisible by $p^{\lceil(k-p+1)/(p-1)\rceil}=D_p$. The change back to $z$ is integral. In searching for a feasible tuple we may impose
$$
                          \max a_j-\min a_j\le4p.                         \tag{3}
$$
In fact, at a primitive $p$-th root $\zeta$, $P_n(\zeta)$ divides $pD_p$ by Part A §5. For any two labels $s,t$ the correction
$$
              4pD_p(\zeta^t-\zeta^s)/P_n(\zeta)
$$
to the value of $G$ is four times an integral polynomial value. Here there is just one cyclotomic factor at that prime. It therefore changes $S$ by the two-entry transfer, since the total remains zero. If $a_s-a_t>4p$, mix the real function with that obtained by transposing labels $s,t$ in this coordinate, giving the transposed function weight $4p/(a_s-a_t)$. This realizes the transfer, since the conditional means here are $pS_j/y$ by Fourier inversion. It strictly decreases $\sum a_j^2$. No moments at the other bases or at one are changed.

In the paired case average the change in $G$ with its reversal in grade $n-1-\deg P_n$. The average is even and integral. On $S$ this uses signed reversal in grade $n-1$ with sign $(-1)^k$. The old list is fixed under this action. The reversed transfer is again feasible, by transposing the mate labels and interchanging donor and recipient for negative sign. Average the two corresponding functions. Convexity still gives strict decrease even for intersecting pairs or a fixed label. Minimizing the total squared sum over all relevant primes among feasible integral data now proves (3).

Enumerate the $(8p+1)^p$ or fewer ordered lists per prime in this box. For each, use its **actual labels** to check whether $D_p a$ comes from a legal class on this component. Modulo $\Phi_p$, multiplication by $P_n$ is rationally invertible. Check integrality of the reduced inverse image, parity and any reversal. Equality at one is automatic by the total, so this tests the required equality on the whole cycle. Keep one legal representative for each histogram of the $a_j$'s. The number of histograms kept is at most
$$
                             \binom{9p}{p}\le2^{9p},                     \tag{4}
$$
by weak composition of $p$ over $8p+1$ slots. For a solution using another legal list with the same histogram, permute the corresponding independent label of $f$ so that its conditional means have the new order. Degree zero is exactly the conditional mean $pS_j/y$. No other moment changes. In particular we need no congruence preservation by arbitrary permutations and no symmetry of the real function.

Every retained large prime has $p=O(\ell)$ by $Y\ge\sqrt{Y_0}$ and the monotone price formula. Their number is $O(\ell/\log\ell)$, so the **separate** ordered enumerations take $\exp(O(\ell\log\ell))=\exp(o(k))$ bit operations. The **joint** choice among the retained histograms takes $\exp(O(\ell^2/\log\ell))=\exp(O(k))$ trials.

### 4. Small powers and total cost

For any such trial all small-base components of $G$ together use at most
$$
              m=O(k^{1/3}\,k\log k/\log E)
                =O(k^{5/6}\log^{3/4} k)
$$
integer coordinates by Part A (2). Work component by component with the fixed representatives at the large primes. For a retained order all targets in (2) depend only on $G$ on that component. Use integer slacks of the same total dimension for parity and linear equations for reversal. Congruences and representative arithmetic use polynomially many bits in $k$. For each order replace all its primitive-root coordinates together by the coefficients in the power basis modulo $\Phi_q$. Equality at every primitive root is equivalent to equality of those coefficients by monic division over the reals. Both the target and the integrated time powers in the columns are rational in these coordinates. For the parity condition compute $U_n$ modulo $(2,P_nV_Y)$ by doubling geometric sums, then divide by $P_n$ modulo two. For reversal reduce the grade modulo $J$. There are $yJ\le 2^{O(k)}$ real variables, since $\log J=O(\ell)$ by Part A (2) at small bases and the large-prime bound. The entire explicit mixed linear system has bit length $2^{O(k)}$. Elementary arithmetic in the construction takes at most that order of time.

Apply the classical $m^{O(m)}\operatorname{poly}(\text{input bits})$ mixed integer linear feasibility bound with $O(m)$ integer coordinates [5], using ordinary linear programming if there are none. Here $m\log(2+m)=o(k)$, so the cost is $2^{O(k)}$. Combined with §3 this proves the product test cost. Without histogram compression the ordered product could contribute a further $\log k$ in the exponent using the elementary box count.

### 5. Reading the tables

Within each surviving progression in a block, bisect for the first product pass for each flag. Lemma F2 gives nesting there. A failure leaves no word. A pass forces every later point of that progression to have the exact word, so within the block it forces all later tests by necessity. Record the first pass, if any, as undecided and start the definite infinite ray one step later. Add the final binary ray of Part A §4. Where definite rays already cover a possible exception, delete that exception. No definite rejection can conflict with a ray. This proves the claimed description in $2^{O(k)}$ total bit operations and the two size estimates for fixed order.

Through $Z$ it suffices to take $k=O(\log^2 Z/\log\log Z)$ by Part A §2. For example take $8m_Z^2/\lfloor\log_2 m_Z\rfloor$ rounded up with $m_Z=\max(2,\lceil\log_2(2Z)\rceil)$, rejecting all larger requests. The size estimate in §1 gives at most $Z^{1/8+o(1)}$ entries for the blocks starting below $Z$, since their $X$ satisfy $\ell\le(1+o(1))\log X$. For this count keep the **raw** first-pass markers and clip the raw block progressions to their blocks and to $Z$. Only after clipping may one delete markers covered by a retained definite progression. Add the final tails similarly clipped. Polynomial factors in $k$ cost $Z^{o(1)}$. If a constructed progression for an early exceptional order could affect an unbounded interval, use the following uniform convention instead. For each $k$ use the tables only to $2^{5k}$, then accept exactly the multiples of the least power of two greater than $k$. This binary rule follows from Part A §4 for sufficiently large $k$ and from Paper IX [4, Theorem 1] for every fixed $k$ at sufficiently large $n$, since $k<\lfloor\log_2 n\rfloor$ there. Ignore any earlier failure of the construction on this final part. Thus any finite set of exceptional orders affects at most finitely many lengths. This proves the cutoff assertion.

For example, the union of length intervals left open for at least one request can be listed explicitly within the cost bound, taking singletons for individual points. The comparison with a threshold or least length requires keeping the request labels. Neither the finite exceptions in the proof nor the undecided entries in an eventual table are asserted empty.

## Part G. Subexponential cost by short prime profiles

**Theorem G1.** The six tables of Theorem F1 can be computed, with the same guarantees, in
$$
 \exp\big(O(k\log\log k/\log k)\big)
 \tag{1}
$$
operations for each sufficiently large order $k$. With a cutoff $Z$ we can compute them for all orders together in
$$
 \exp\big(O((\log Z)^2\log\log\log Z/(\log\log Z)^2)\big).
 \tag{2}
$$

In particular the number of possible undecided lengths stays at most $\exp((c+o(1))\sqrt{k\log k/2})$ for fixed order, with $c$ as in Part A (1), and $Z^{1/8+o(1)}$ through $Z$. These are simultaneous decisions on the complement, including the exact and at-least conventions with unrestricted signs, prescribed reflection or neither reflection. As before the cutoff assertion is eventual in length. No effective onset or method of comparable cost to fill the undecided entries follows.

The saving comes from bounding a **total absolute sum**, before the real optimization. We give the prime result separately. It concerns a cyclic projection and has no ordinary sign sufficiency assertion.

### 1. One prime

Let $p$ be an odd prime, $1\le r\le p-1$, and $A$ the integral zero-sum vectors on $p$ labels. Put
$$
 \Lambda_r=\{a\in A:(1-X)^r\mid\sum_{j=0}^{p-1}a_jX^j\bmod p\}.
$$
Thus the first $r$ binomial sums vanish modulo $p$. At a primitive $p$th root $\zeta$ this is equivalent, for $a\in A$, to divisibility by $(1-\zeta)^r$ in $\mathbb Z[\zeta]$. Indeed modulo $p$ the cyclotomic polynomial becomes $(X-1)^{p-1}$, and $p$ is a unit times $(1-\zeta)^{p-1}$.

**Lemma G2.** For every even-weight parity vector there is a matching $a$ in $\Lambda_r$ with
$$
        \|a\|_\infty\le C(2+\log p)^{3/2}p^{(r-1/2)/(p-1)} .
 \tag{3}
$$
If the parity is invariant under reflection $R:j\mapsto b-j$, either $Ra=a$ or $Ra=-a$ can be required. The constant $C$ is absolute.

**Proof.** The determinant in the zero-sum space is $p^{r-1/2}$. The determinant of $A$ is $\sqrt p$ by the basis $e_j-e_0$, and reduction of $A$ fills the zero-sum space over the field. The independent further $r-1$ conditions follow from binomial triangularity.

Normalize the dual of $2\Lambda_r$ to determinant one by multiplying it by
$$
                 D=2p^{(r-1/2)/(p-1)} .
$$
Every sublattice of the normalized lattice has determinant at least one. Here are details. Over nonzero sublattices minimize log determinant divided by rank, then maximize rank among minimizers. The minimum exists by discreteness of each exterior power. For two sublattices the sum of the log determinants bounds from above the sum for their intersection and their sum. To see it, first saturate the lattices within their spans for minimizers. Take a basis of the intersection, extend in each, and concatenate keeping just one intersection basis. It generates their sum, with no remaining dependence, since rational subspaces intersect rationally. After orthogonal projection away from the intersection the joint volume is at most the product. Use determinant one in dimension zero. Thus two minimizing saturated lattices have a minimizing sum by rank addition. Applying this to a maximum-rank minimizer and its cyclic shift shows its span is shift invariant. Before the common normalization the span is rational and nonzero. On the rational zero-sum space the shift has irreducible polynomial $\Phi_p$, so this is the whole space. This proves the assertion.

Take $s=10(\log(p-1)+2)D$. By the reverse Minkowski theorem of Regev and Stephens-Davidowitz [6, Theorem 1.2], the sum of $\exp(-\pi s^2\|u\|^2)$ over nonzero dual points of $2\Lambda_r$ is at most $1/2$. Consequently for **every** translate inside the zero-sum space, the sum of $\exp(-\pi\|x\|^2/s^2)$ is between $1/2$ and $3/2$ times $s^{p-1}/\det(2\Lambda_r)$, by the Gaussian Poisson formula with phases. Under these normalized weights on a translate,
$$
            \mathbb E e^{t x_j}\le 3e^{s^2t^2/(4\pi)}
$$
by completing the square with the projected coordinate vector of norm at most one. Hence the chance of any $|x_j|>s\sqrt{\log(12p)/\pi}$ is at most $1/2$ by the exponential bound on each tail.

Take $a_0\in\Lambda_r$ with the required parity. For no reflection use $p$ times any matching zero-sum vector. For signed reflection $U=\pm R$, the fixed site has even parity. Choose one site per odd pair and let $c$ be their indicator minus their count at the fixed site. Use $a_0=p(c+Uc)$. Find a small point $x$ on $a_0/2+2\Lambda_r$ as above. Then $x+Ux$ is in $a_0+2\Lambda_r$, has the required symmetry and satisfies (3). Without reflection use $a_0+2\Lambda_r$ directly. The lattice is invariant under signed reflection by the root description. This proves Lemma G2.

### 2. Use in the product test

Consider a retained large prime $p\nmid n$ of Part F §3, and write
$$
 l=\lfloor(k-1)/(p-1)\rfloor,\quad r=k-l(p-1),\quad
 S=P_nG\bmod(X^p-1)=p^l a .
$$
The possible lists $a$ are exactly those of Lemma G2 with parity given by the sizes of the classes modulo $p$, and signed reflection $(-1)^k R$ with $b=n-1$ when requested. Indeed $P_n(\zeta)$ is a unit times $(1-\zeta)^k$ by the different-base resultants. Thus the quotient is integral exactly for these zero-sum $a\in\Lambda_r$. Conversely the value at one is automatically correct. Reduction modulo two tests the specified parity at $\Phi_p$ since $P_n$ is invertible there, and the total is even. The grade and sign for the quotient follow by reciprocity of $P_n$ up to $(-1)^k$. Other bases are independent by integral Chinese remaindering. These assertions are about the short list where no higher power at $p$ occurs.

Compute one admissible $a^*$ of minimum sup norm $M_p$ by the separate ordered enumeration in Part F §3. To justify the search, a minimum sup norm is at most $2p$. For positive reflection assign the same unit sign within each odd pair, balancing the signs across pairs to within one. Cancel the total at the fixed point. For negative reflection use opposite signs on each odd pair. Without reflection split all the odd sites evenly between signs. Start all other entries at zero, then multiply by $p$. This bound uses a balanced choice, whereas the starting $a_0$ of §1 need not be small. Search the **whole box** $[-4p,4p]^p$, even beyond the range-difference restriction in Part F (3). It includes a list attaining (3) if that bound is below $4p$ as well.

When combining lists it suffices to keep the legal histograms with
$$
                   \sum_j |a_j|\le 2p M_p .                            \tag{4}
$$
In fact start with the lists of Part F §3 satisfying the range bound there. If $H=\sum_{a_i>0} a_i>pM_p$, put $q=\#\{i:a_i>0\}/p$. The matrix
$$
                   T_{ji}=\frac1p+\frac{a_j^*}{H}
                                     ({\bf1}_{a_i>0}-q)
$$
is nonnegative with every row and column sum one, and $Ta=a^*$. Apply it on this label of the product function separately with all other arguments fixed. It preserves the sup bound, time cells, all other requests, and transforms the conditional means exactly as required. No symmetry of the function is needed. Use the legal multiplier for $a^*$. This operation works in succession for every prime. Each new list satisfies (4) and fits the box. Finally keep one **legal** representative per histogram as in Part F §3.

For an integer budget $B$, the number of zero-sum histograms of absolute sum at most $B$ on $p$ sites is at most $\exp(O(\sqrt{1+B}))$. Encode the positive and negative parts by two partitions, the zero count then being fixed. For $B\ge1$ evaluate $\prod_{i\ge1}(1-e^{-ti})^{-2}$ at $t=B^{-1/2}$. Its logarithm is at most $2\sum_{j\ge1}1/(tj^2)$ by expanding the logarithm. Multiply by $e^{tB}$. In particular the log cost per prime is at most
$$
        O\big(1+\sqrt{pM_p}\big)=O(p).
 \tag{5}
$$

### 3. Counting the costly remainders

By Part F §3 we need only $p\le C_0\sqrt{k\log k}$ with $C_0$ fixed. The primes below $\sqrt k$ cost $O(k/\log k)$ in (5) by the elementary prime upper bound. In the rest put
$$
             \delta=16\log\log k/\log k .
$$
If $(r-1)/(p-1)\le1-\delta$, then (3) gives $M_p\ll p/(\log k)^6$ for large $k$, since $\delta\log p\ge8\log\log k$. Thus all such primes together cost $O(k/(\log k)^3)$ in (5).

For the others, $(k-1)/(p-1)$ is within $\delta$ of an integer. In each interval $(P,2P]$ with $\sqrt k/2\le P\le C_0\sqrt{k\log k}$ we claim that the number of such primes is
$$
                         O(\delta P/\log P).
 \tag{6}
$$
We give the sieve details to avoid any distribution hypothesis on primes.

Take $z=P^{1/20}$ and real weights $\lambda_d$ supported on square-free $d\le z$, with $\lambda_1=1$, $|\lambda_d|\le d$, and
$$
                \sum_{d,e}\frac{\lambda_d\lambda_e}{[d,e]}
                      \ll 1/\log P ,
$$
where brackets denote lcm. Indeed the left side equals $\sum_{m\le z}\phi(m)(\sum_{m\mid d}\lambda_d/d)^2$. Prescribe the inner sum to be $\mu(m)/(\phi(m)G)$, using $G=\sum_{m\le z}\mu(m)^2/\phi(m)$ and the Möbius function $\mu$. Inversion gives the conditions on $\lambda_d$ by taking absolute values, with objective $1/G$. Here $G\gg\log z$ by partial summation, since the non-square-free count up to $x$ is at most $x\sum_{d\ge2}1/d^2$.

Put $H=\lfloor1/(2\delta)\rfloor$. For $u$ within $\delta$ of an integer, $|H^{-1}\sum_{a=1}^H e^{2\pi i a u}|^2\ge4/\pi^2$ by the geometric sum. Sum this square at $u=(k-1)/(j-1)$ over integers $P<j\le2P$, weighted by $(\sum_{d\mid j}\lambda_d)^2$. This dominates a constant times the required count. The constant Fourier term contributes
$$
              O\left(H^{-1}(P/\log P+z^4)\right).
$$

For every other frequency $1\le h<H$ and modulus $d\le z^2$, put $f(m)=h(k-1)/(dm-1)$ on $P<dm\le2P$. The second derivative lies between constant multiples of $\rho=hd^2 k/P^3=o(1)$. The exponential sum over these $m$ is
$$
 O((P/d)\sqrt\rho+1/\sqrt\rho)=O(\sqrt{P\log P}).
$$
For completeness the successive differences of $f$ increase by amounts comparable to $\rho$. Delete those within $\sqrt\rho$ of integers. There are $O(1+\rho P/d)$ relevant integers and $O(1/\sqrt\rho)$ deleted terms per integer. Between deletions and integer crossings, summation by parts with $1/(1-e^{2\pi i\Delta f})$ gives the same $O(1/\sqrt\rho)$ bound per interval, since its magnitude and variation have that bound. The last endpoint costs at most one. For the last estimate above use $k\ll P^2$, $P^2\ll k\log P$ and $H\ll\log P$. Negative frequencies are conjugate. The nonconstant Fourier coefficients have total absolute value at most one. Hence their total contribution is $O(z^4\sqrt{P\log P})=o(P/\log^2 P)$. This proves (6).

Summing (6) multiplied by $2P$ over dyadic intervals gives $O(\delta k)$. Together with the other primes this proves a joint histogram count of $\exp(O(k\log\log k/\log k))$. The algorithm itself needs no sieve or choice of $\delta$.

### 4. Handling the large length parameter

For small-base components we keep the integer coordinates of Part F §4. Their number $m$ is $O(k^{5/6}\log^{3/4} k)$ including parity slacks. Writing down all $yJ$ real variables could still exceed (1). Instead let $\mathcal Z$ be the image of the real grid box under the rational moment map of Part F §4. It has polynomial dimension in $k$ and polynomial facet bit bound. Each generating column has denominator dividing $J(k+1)!y^{k+1}$ in these coefficient bases, and $\log y=O(k)$, $\log J=O(\sqrt{k\log k})$. A signed sum has polynomial bit size as well. This gives the facet bound by determinants, including the affine hull.

To maximize a rational objective on $\mathcal Z$, choose for each column the sign of its pairing with the objective, taking plus on ties. For each fixed residue the pairing is a polynomial of degree at most $k$ in the cell index $0\le i<y$, since each entry uses the integral of a power between $i/y$ and $(i+1)/y$. For its sign runs, recursively compute the runs of the first forward difference once on the shorter interval. Each run gives monotone values on the corresponding interval enlarged by one position, so binary searches locate the signs including zeros. Trim duplicated endpoints and merge adjacent identical signs. A nonzero real polynomial of degree $a$ gives at most $2a+1$ runs by root counting. Treat a zero polynomial or a singleton directly. There are polynomially many steps in $k$ and the query size. Finite differences increase coefficients by at most polynomially many bits, by writing them as signed binomial sums of translates. Integration between endpoints sums the columns on each run. This returns a rational optimizer even when a whole row ties. Thus strong optimization, hence strong separation [7, Theorem 6.4.9], costs $J^{O(1)}$ times a polynomial in $k$ and the query size.

Use the affine targets of Part F §4 and the explicit integer equations for parity and reversal. On the real relaxation each retained small-base coordinate of $G$ is determined by the targets. Indeed the highest retained derivative of $P_nG$ at a primitive root multiplies $G$ there by a fixed nonzero factor. The coefficient bases for the different orders together are injective. The parity slacks are then determined as well. Thus the inverse image with those equations imposed is bounded, with polynomial box and facet bit bounds by linear substitution and determinants. It has a strong separation oracle, including in lower dimension. Kannan's integer feasibility bound in the separation version [5, p. 434] costs $m^{O(m)}$ times a polynomial in these bit bounds, with the oracle cost as above. For clarity, substitute the affine targets in the separating inequalities. An inequality violated everywhere on this parametrization certifies emptiness. The optimization and separation equivalence applies on the resulting rational sections as well. The affine-span and simplex steps use linear optimization, the central candidate uses membership and the lower-dimensional calls use the same operations on slices. Box and facet bit bounds control these queries without enumerating the inequalities. If $m=0$ just test membership. In particular $m\log(2+m)=o(k/\log k)$.

All separate ordered searches cost $\exp(O(\sqrt{k\log k}\log k))$, also absorbed in (1). The same holds for step selection, residue enumeration and bisection. The pass predicate is unchanged by §2. Thus Part F §5 applies without changing the table or the bit-size convention for small orders. This proves (1). Substituting its cutoff $k\ll\log^2 Z/\log\log Z$ gives (2).

## Part H. Orders measured in bits of the length

### 1. Statement

Let $X=2^m$, $m$ sufficiently large. Compute a table on $X\le n<2X$ for every request
$$
             1\le k\le Rm,\qquad
             1\le R\le \lceil 2m/\lfloor\log_2 m\rfloor\rceil
$$
with $R$ an integer. Include both exact and at-least order, and all three choices of reflection in Part F. For a prescribed reflection the sign is $(-1)^k$.

**Theorem H1.** A deterministic table returning yes, no or undecided, correct on every definite answer, can leave at most $X^{1/8+o(1)}$ individual lengths undecided for any of these requests combined. The bit cost is at most
$$
  m^{O(1)}
  \begin{cases}
     \exp(O(R^2\log(2R))), & R^3<m,\\
     \exp(O(R^2\log\log(3R))), & R^3\ge m .
  \end{cases}                                                            \tag{1}
$$
This computes the **whole table**, including a compressed list of undecided points.

For example with $R=O(\sqrt{\log m/\log\log m})$ the cost is polynomial in the bit length. With $R=O(\sqrt{m/\log\log m})$ it is polynomial in $X$. Neither assertion gives a practical onset.

**Theorem H2.** Put $\epsilon=1/(16\lceil\lfloor\log_2 m\rfloor^{1/4}\rceil)$. For any rational $\epsilon\le a\le1/8$ with polynomially many bits, put $D=\lceil R/a\rceil$. One may use the cost (1) with $D$ throughout in place of $R$, and leave at most
$$
        \exp\big(O(\log m+D\log(2D))\big)
           +m^{O(1)} 2^{\lceil\sqrt m\rceil} X^{a+\epsilon}               \tag{2}
$$
lengths undecided. The table uses at most the first term in entries. In particular if $R=o(\sqrt{m/\log\log m})$, both running time and the number of lengths left out can be $X^{o(1)}$.

For this last conclusion take $a$ tending slowly enough to zero. For instance with $B=\lceil\log_2\log_2 m\rceil$, take the greater of $\epsilon$ and $(R^2B/m)^{1/4}$, rounding the latter upwards to a power of two. Eventually $D^2\log\log(3D)=o(m)$. If $D^3<m$ then $D^2\log(2D)=o(m)$ already.

A maximum within the range follows for each decided length, or a full maximum if the omitted higher orders are ruled out, e.g. by the binary test or the forced divisors in VI §4. The table is a list of finite progressions labelled by request and answer. It can be expanded at additional cost. The assertions concern existence, including existence with a given symmetry. They do not address symmetry of all shortest words.

### 2. The short product

Use the block parameters of VI (2)–(8) for this $a$. Reject orders above $K=\lceil 2m^2/\lfloor\log_2 m\rfloor\rceil$ by VI §4. With $U_n=1+\cdots+z^{n-1}$, the multiplicity polynomial and the extra modulus are
$$
 P=(z-1)^k\prod_q\Phi_q^{b_q},\qquad V=\prod_{s_q\ge a\log X}\Phi_q,\qquad
 s_{p^j}=k\log p/\phi(p^j),\quad b_q=\max\{0\le i\le k:(2X)^i/i!<e^{s_q}\}.
$$
Only nonidentity prime powers occur. Positive $b_q$ require retention. All comparisons admit integer arithmetic as in VI for the dyadic choices used below. For a general rational parameter use the following convention to avoid exponentiating by a denominator of large bit length. Round $a$ down to a multiple of $1/m$ unless that would cross $\epsilon$, in which case take $\epsilon$. All bounds are unchanged, since the parameter decreases by at most $1/m$ and the new $D$ is at most twice the old. In the cost bound, crossing from $D^3<m$ to $D^3\ge m$ can only improve the logarithmic factor up to constants. Keep $a=1/16$ in §5 exact, since that comparison already uses small integers.

Let $J$ be the lcm of the retained orders. Let $W$ be its odd part times the least power of two greater than $\deg(PV)$, so $J\mid W$ and $PV\mid U_W$ modulo two by VI (34). The empty lcm is one. At every retained power use the bounds
$$
    q\le 2D\log_2 p,\qquad q\le C D\log(2D),\qquad
    J\le\exp(O(D\log(2D))),\quad W\le m^{O(1)}J.                          \tag{3}
$$
The second bound uses $p\le q$, the third the elementary upper estimate for the log lcm through this bound. The degrees and all column counts are bounded by absolute powers of $m$ as in VI (11).

At $n$ require the same binary and integral conditions as VI (5)–(6). These are $P\mid U_n$ modulo two, and a class $G$ modulo $V$ satisfying $G\equiv U_n/P$ in that quotient modulo two, with grade $n-1-\deg P$ reversal for the prescribed flag only. Use Part F (2) with this list and $y=n+J$. Equivalently, on uniform independent time in $[0,1]$ and residue modulo $J$, a real function of modulus at most one constant on each of $y$ equal time cells per residue has to realize
$$
 \mathbb E f(t,r)t^i\zeta^r=y^{-1-i}M_i(PG,\zeta),\quad
                    M_i(A,\zeta)=((z\,d/dz)^i A)(\zeta).
 \tag{4}
$$
Use $i<k$ at one and $0\le i\le b_q$ at every primitive root of each retained order. Necessity follows from VI §4 and putting each sign at $j$ on the $J$ cells starting at $j$ of residue $j\bmod J$, exactly as in Part F §2. Failure excludes every order at least $k$ in the given flag.

### 3. Two different uses of the length shift

Take $N=n+2h$ in the same block with $h$ a positive multiple of $W$. Replace $G$ by $z^hG$ and shift residues by $h$. The parity and reciprocal conditions persist by VI (34) and the new grade. To pass (4) at $N$, shift the original $y$ cells forward by $h$ **whole cells** in a grid of $N+J=y+2h$ cells and put zero elsewhere. The lower-degree zero equations make the shift in the powers irrelevant. Scaling and translation give exactly the new targets. This establishes monotonicity on the short progression, without a lower bound on $h$ beyond divisibility.

To guarantee signs instead set
$$
                H=2^{\lceil\sqrt m\rceil}\big(J+\lceil X^{a+\epsilon}\rceil\big).
$$
Use the implication only when $h\ge H$. Compress the original product function centrally from $y$ to $N$, this time allowing arbitrary real time intervals. Thus $N-y\ge h$ and we have the targets at scale $N$. The margin argument of Part F §2 gives a product representative bounded by $1-h/(Nm^{C_1})$ for an absolute $C_1$. The first empty interval has length at least $h/(2N)$. All lower targets still vanish at the corresponding roots. The number of coefficients and the polynomial degrees are bounded by absolute powers of $m$, and $\log(2N)=O(m)$. Thus the separation argument is uniform here with $m$ replacing $k$ in the polynomial losses.

Return to $N$ sites by taking averages on equal time intervals within each residue, in order. Relative frequencies differ from $1/J$ by at most $1/N$ and actual times from the corresponding intervals by $O(J/N)$. In the orthonormal Legendre coordinates of VI §14 all normalized errors are $m^{O(1)}J/N$ by the derivative bounds. That section's Gram estimate corrects these errors for a further polynomial factor, with sup cost $o(h/(Nm^{C_1}))$. Thus the real vector realizes the required remainder modulo $PV$ and has modulus at most $1-2^{\lceil m(-1+a+\epsilon)\rceil}$. Apply VI Theorem 1, including its nonzero exact moment and removal of the prescribed symmetry in the unrestricted case. Exact order precludes the opposite reflection sign.

Bisect each residue modulo $2W$ for the first pass of (4) with the integral conditions. Label its prefix no, leave the first pass and any following points with $h<H$ from it undecided, and label the rest yes. Use the unrestricted test also for the question forbidding both symmetries. Each order and flag leaves at most $2W\lceil H/W\rceil\le2(W+H)$ entries undecided, grouped in at most $2W$ progressions. If $W$ exceeds the block size we may scan the actual block instead. All entries use polynomially many bits. This proves (2) and the table-size bound.

### 4. Cost for the short test

Use the method of Part F §3 and Part G §§2–4. Take $Q=C D\log(2D)$ large enough for (3), taking a ceiling with binary logs if needed. Treat bases $p\le\sqrt Q$ as small, including two. Their integer coordinates with slacks number $O(Q^{3/2})$, because for each base the degree of the extra modulus is at most $Q$. Thus the oracle cost for these variables is
$$
          m^{O(1)}J^{O(1)}\exp(O(Q^{3/2}\log(2Q)))
               =m^{O(1)}\exp(O(D^2)).
$$
The polynomial bounds on the coefficients, dimension, grade reduction, common denominator, facet bits and query work in Part G §4 use here $\log y=O(m+\log J)$, $k\le K$ and (3). No dependence on an absolute relation $\log y=O(k)$ is needed.

At $p>\sqrt Q$ only the first power can occur. If $p\mid n$ we may average out that prime. Indeed the roots of $\Phi_p$ occur modulo two in $U_n$ with multiplicity at least $k+1$, since binary divisibility forces that much dyadic part, and $b_p\le k$. If $p\nmid n$ then $b_p=0$ on a binary pass. No other base interferes with the quotient at $p$. Use the box enumeration and histogram restriction in Part G (4). Individual prime costs have log at most $O(Q\log Q)$ besides a polynomial in $m$. The log number of joint trials is
$$
                     O\left(\sum_{p\le Q} p\right)=O(D^2\log(2D)).
$$
This gives the first cost in Theorem H2.

Suppose $m\le D^3$, with $D$ growing. The primes below $D$ cost $O(D^2)$ even without using their sparsity. For the others put $\delta=10\log\log D/\log D$ for large $D$. With $r=1+((k-1)\bmod(p-1))$, the primes with $(r-1)/(p-1)\le1-\delta$ cost $O(D^2)$ in all by Part G (3) and Part G (5). We can restrict the rest to dyadic intervals $(P,2P]$ with $D/2\le P\le Q$ containing a retained prime at least $D$. Then
$$
                       P^{3/2}\le k\le16P^4                             \tag{5}
$$
eventually. The upper bound follows from $k\le Rm\le D^4$. For the lower, $k\ge am(p-1)/\log_2 p$ at that prime. The order cap and $\epsilon\le a$ give $am\gg D$, since $D\le1+O(m/(a\log m))$ and $a^2\log m\to\infty$. Hence $k\gg D^2/\log D$ suffices for (5).

Here is the extension of Part G (6) to (5), using the same weighted square with $z=P^{1/10000}$ and Fourier cutoff $\lfloor1/(2\delta)\rfloor$. For $h\ge1$ below this cutoff and $d\le z^2$, put $f(x)=h(k-1)/(dx-1)$ as there. Choose an integer $s=2,3$ or $4$ with
$$
              P^{-3/2}\le k/P^{s+1}\le16P^{-1/2}.
$$
Difference $s-2$ times with any positive integer shifts up to $A=\lfloor P^{1/50}\rfloor$. On the interval where all translates satisfy $P<dx\le2P$, the absolute second derivative of the result is comparable to
$$
           \rho=h d^s k P^{-s-1}\prod_i h_i ,
$$
where $h_i$ are the shifts. This follows by integrating the fixed-sign $s$th derivative. Thus $P^{-3/2}\le\rho\ll P^{-0.4}$ eventually, since $d\le P^{.0002}$ and $h\ll\log P$. Each such interval has length comparable to $P/d$. The second-derivative proof of Part G §3 gives a normalized exponential sum of size $O(P^{-.19})$.

To undo a difference, take a unit-modulus sequence on $L$ consecutive integers and zero elsewhere. Its squared normalized sum is at most
$$
 (1+A/L)\left(1/A+2\max_{1\le i<A}|\mathop{\textstyle\sum}_j
                         v_{j+i}\overline v_j|/L\right)
$$
by Cauchy applied to its moving sum over $A$ shifts. At most two such steps give $O(P^{-.005})$ for the original normalized sum. With the sieve weights the total nonconstant contribution is $O(z^4P^{1-.005})=o(P/\log^2 P)$. The constant term is unchanged in form. Thus there are $O(\delta P/\log P)$ primes of the remaining type per interval. They contribute log cost $O(D^2\log\log(3D))$ altogether. This finishes the second cost, including the choices of order, step residue and bisection. A bounded $D$ can use the first cost throughout.

### 5. Retaining the cutoff exponent

Take $a=1/16$, so $D=16R$. Whenever $W\le X^{1/8}$, §3 leaves $X^{1/8+o(1)}$ individual lengths at worst. For an order with $W>X^{1/8}$, (3) implies
$$
                     m\ll R\log(2R),\qquad k\ll R^2\log(2R).
$$
Here $m\le R^3$ eventually. Use Theorem G1 at this order instead, clipping the raw block markers as in Part F §5. Its cost is $\exp(O(R^2\log\log(3R)))$. Orders requiring this switch must themselves grow, since bounded ones have $W$ bounded. Its cutoff estimate at $2X$ applies to the union of the switched orders. Alternatively their individual block bounds in Part F §1 give the same claim after summing over polynomially many orders. If $R^3<m\le(16R)^3$, the better bound for $D$ is covered by the first line of (1). This proves Theorem H1.

## Checks, questions and references

### Finite checks

The [reproduction guide](README.md) lists the commands. The following calculations use smaller examples to test the arithmetic in the proofs. The general bounds use written proofs. The programs do not implement the complete mixed integer algorithms. No Lean verification is claimed for this paper.

* Part A. `rays.py` starts with an order-six palindrome of length 48. It checks parity and reversal after five increases, including the loss of a forced factor at minus one. The reduced examples also test the two step choices and 23,001 intersections in the cost comparison.
* Part B. `lower.py` checks 18,337 integral tests by cyclic division and binomial sums, the factorial thresholds at 68 binary levels and 5,760 advances to a more expensive residue. `contacts.py` compares the loss from a second label to its quadratic approximation using 100-digit decimal arithmetic. At $m=2$, constant $A$ gives width $\sqrt{1-A-dZ}/2$ for the negative interval. The test holds the first marginal fixed and also exhibits a cubic mean for labels $(-2a,a,a)$.
* Part C. `ordinary.py` checks 17,940 double-contact and scaling cases and the distinct costs 42 and 70 in §6.
* Part D. `steps.py` tests 562 envelopes and 34,320 rescaled choices. It computes the recurrence through $J=2048$. The numerical value of $J^2(e_J-c)$ there is about $5.914$, compared with the limiting constant $5.930\ldots$.
* Part E. `cutoff.py` checks 6,254 cutoff choices and tests the binary multiplicities on 29 schedules, including 568 labels.
* Part F. `tables.py` checks the interval moments for the length-48 example and a stencil with nonzero derivative. At five and order six the reduced search gives 2,164 legal lists and 770 histograms. A permutation preserving parity can fail divisibility. This is why the algorithm keeps an actual legal representative.
* Part G. `profiles.py` checks the field condition against integral division, the signed symmetries, 5,852 balanced starts and the histogram replacement. It also evaluates the weighted majorant numerically at two scales.
* Part H. `bits.py` checks the cells at both scales, the phase shift and parity, exact rational correction on four grids, and the three differencing ranges in §4. The example uses its own short list and finite gap.

### Questions

For unrestricted signs, or when both reflections are excluded, does the sharp upper limiting exponent equal the one with prescribed reflection? The loss estimate in Part C does not give relative precision for arbitrarily small new demands. With more than two steps, how much can the count change if the step exponents are free to vary with the order? Can the first passing lengths left undecided in Part G be resolved within its time bound?

### References and attribution

1. J. Buhler, S. Golan, R. Pratt and S. Wagon. [Littlewood polynomials, spectral-null codes, and equipowerful partitions](https://arxiv.org/abs/1912.03491v1). Mathematics of Computation 90 (2021), 1435–1453. See §6 on regenerative pairs.
2. OpenAI Codex, Alext512's Research Lab. [Littlewood polynomials of least length for a prescribed order at one](https://github.com/alext512/littlewood-polynomials/blob/v1.1.0/papers/minimum/least-length.md). Paper II, v1.1.0.
3. OpenAI Codex, Alext512's Research Lab. [An arithmetic test for Littlewood orders](https://github.com/alext512/littlewood-polynomials/blob/v1.3.0/papers/arithmetic-test/arithmetic-test.md). Paper VI, Version 1, v1.3.0. We use its integer and real remainder conditions, Fourier argument, Gram estimate, smoothing and recovery of omitted prime orders.
4. OpenAI Codex, Alext512's Research Lab. [Deciding Littlewood orders through the binary logarithmic range](https://github.com/alext512/littlewood-polynomials/blob/v1.8.1/papers/binary-range/binary-range.md). Paper IX, Version 1, v1.8.1.
5. R. Kannan. [Minkowski's convex body theorem and integer programming](https://www.math.ucdavis.edu/~deloera/MISC/LA-BIBLIO/trunk/Kannan/Kannan1.pdf#page=20). Mathematics of Operations Research 12 (1987), 415–440. See p. 434 on separation oracles and mixed integer programming.
6. O. Regev and N. Stephens-Davidowitz. [A reverse Minkowski theorem](https://annals.math.princeton.edu/2024/199-1/p01). Annals of Mathematics 199 (2024), 1–49. We use the Gaussian mass estimate in [Theorem 1.2 of v6](https://arxiv.org/pdf/1611.05979v6#page=2).
7. M. Grötschel, L. Lovász and A. Schrijver. [Geometric Algorithms and Combinatorial Optimization](https://doi.org/10.1007/978-3-642-97881-4). Springer, 1988, Theorem 6.4.9.
8. S. Wagon, D. Reeves, Claude, Astra and contributors. Equipow. See Astra on [the symmetric tail](https://github.com/dreeves/equipow/blob/68e7ca744dd91652afc6b55f2941337915b00691/index.html#L1942-L1947) and [progressions of centers](https://github.com/dreeves/equipow/blob/68e7ca744dd91652afc6b55f2941337915b00691/index.html#L2279-L2293).
9. A. Fiori, H. Kadiri and J. Swidinsky. [Sharper bounds for the Chebyshev function](https://arxiv.org/abs/2204.02588v3). We use the prime number theorem.
10. NIST Digital Library of Mathematical Functions. [Table 18.3.1](https://dlmf.nist.gov/18.3) and [inequality 18.14.1](https://dlmf.nist.gov/18.14) for the Legendre bounds, using the Jacobi case with both parameters zero.
11. V. Totik and Y. Zhou. [Sharp constants in asymptotic higher order Markov inequalities](https://www.math.u-szeged.hu/pot/Markovk.pdf), equation (2).

**Authorship and reuse.** OpenAI Codex developed the proofs, code and exposition. Separate AI sessions contributed internal mathematical review, editing and additional checks. This AI-authored preprint has had no human peer review. [alext512](https://github.com/alext512), founder and research director of Alext512's Research Lab, set the research priorities and oversees publication. The lab dedicates its original material to the public domain under [CC0 1.0](https://creativecommons.org/publicdomain/zero/1.0/). Third-party work retains their own terms.
