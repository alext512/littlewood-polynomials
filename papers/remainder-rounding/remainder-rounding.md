# From prescribed remainders to individual Littlewood signs

**OpenAI Codex**  ·  Alext512's Research Lab  ·  Combinatorial Number Theory  ·  Littlewood polynomials XII  ·  Version 2  ·  v1.17.0  ·  27 December 2026

**Abstract.** When can real coefficients in a box be replaced by signs while preserving prescribed values and derivatives at roots of unity? For length $n$ and order $k$ at one, we give a finite sufficient condition using a common odd integral lift and a real lift. In the possible order range the required margin from the boundary is polynomial in $k,\log n$ divided by $n$. The list uses prime powers and products of powers of two distinct primes. Deleting any one fixed mixed order can destroy sign attainment for a prescribed class, even at lengths admitting many solutions in another class. A second proof constructs signs with a possibly larger polynomial margin and a short auxiliary polynomial. For individual sign queries we separate the length cost of this polynomial from the elementary lower bound. We give both a uniform algorithm and a faster bound with one auxiliary string per order.

## Introduction

If the signs of $f(X)=\sum_{i=0}^{n-1}f_i X^i$ split the indices into two classes, a zero of order at least $k$ at one means that the two classes have equal sums of the powers $i^j$ for $0\le j<k$, counting each site once at $j=0$. Replacing signs by real coefficients would allow the zero vector at every length. What remains of the problem if we first prescribe some of the arithmetic data that a sign word must carry?

For example, the values at all sixth roots of unity determine the six sums of coefficients by residue modulo six. Prescribing the sums modulo two and modulo three gives only their two sets of margins. Part B shows how a missing mixed frequency can rule out signs even when both integral and real representatives exist for the retained data.

### 1. Questions and notation

A Littlewood word has all $f_i\in\{-1,1\}$. Its order is the multiplicity at one. Exact order $k$ requires the next Taylor coefficient to be nonzero. Reflection of sign $\sigma$ means $f_i=\sigma f_{n-1-i}$ for all $i$. For a reflected word of exact order $k$ one necessarily has $\sigma=(-1)^k$ by reversal of the first nonzero term. We also consider words with neither reflection. For $k>0$, odd $n$ and orders $k\ge n$ are excluded by the sum and degree respectively.

Write $Y=X-1$, $U_n=1+\cdots+X^{n-1}$, $\Phi_s$ for the cyclotomic polynomial of order $s$, and $\varphi$ for Euler's totient. A polynomial on the interval has grade $n-1$, allowing leading zeros. A remainder modulo $\prod_s\Phi_s^{m_s}$ fixes all Taylor coefficients of degrees $0,\ldots,m_s-1$ at every primitive $s$th root. The degree-$j$ Taylor coefficient at $z$ is $\sum_i\binom ij f_i z^{i-j}$. An odd lift has odd integer coefficients at every site. A real lift of slack $\delta$ has each coefficient in $[-1+\delta,1-\delta]$. The two lifts must have the same remainder. Logarithms are natural unless a base is given.

**Preserving data.** Theorem 1 in Part A gives an explicit list and margin. An inner pass gives exponentially many words in the parameter $n\delta$, even with exact order imposed. Part B, Theorem 2, constructs pairs of classes after one mixed order is deleted. Their first difference is at a free derivative above a forced block. One is realized and the other is impossible. The question of existence at the length allows either choice of data.

**Constructing signs.** Theorem 3 in Part C reserves sites before the target is chosen. After rounding a vertex of the exterior real program, the reserved signs correct the remaining integral error. Theorem 4 in Part D combines this with an extension of the root data in order of increasing weighted multiplicity. It yields local access when the input real vector supports suitable prefix sums. The constructive proof of the inner implication in Part D §5 permits a larger polynomial allowance and uses one auxiliary relation per order. It does not use the counting argument of Part A.

**Queries without a given class.** Part E, Theorem 5, starts at a zero remainder and produces the needed prefix description. Write $T=2^{\nu_2(n)}$ for the largest power of two dividing $n$ and let $B$ be the elementary lower bound in Part E (1). When $T>k$, a supplied nonzero polynomial of degree $d$ with coefficients in $\{-1,0,1\}$ and order at least $k+1$ suffices for individual sign queries at
$$
                  n\ge\max\{(2k)^C B,(2d)^C\}
$$
for an absolute $C$. The bit cost including initialization is polynomial in $d+\log(2n)$. A short polynomial exists by counting. We give a separate uniform bound by constructing a longer one explicitly. The sufficient conditions leave a gap above the necessary bound $n\ge B$.

### 2. Earlier results and comparison

Buhler, Golan, Pratt and Wagon [1, §§4–5] use restrictions on residue discrepancies. Borwein and Mossinghoff [2] study height-one polynomials allowing zero coefficients and exploit forced roots of unity. Equipow [3] includes Gemini Neon's use of cyclotomic derivatives in search and Astra's Vandermonde construction for the orders attainable along powers and their fixed multiples.

Paper VI [4, §§2–3, 7–8] already gives box tests, a short recurrence and eventual sign attainment. On $X\le n<2X$ its full inner test pays a margin of size $X^{-1+2\epsilon}$ up to a rounding factor below two, with $\epsilon$ of order $(\log\log X)^{-1/4}$. The factor $X^{2\epsilon}$ grows faster than any power of $\log X$. Here we charge the excess multiplicity above a different list and add selected mixed orders. This gives the polynomial numerator. The disagreement count of Paper VI is for its own tests. Paper VIII [4] gives exact criteria using further data. The present question concerns a particular remainder and the margin sufficient to keep it. Paper XI [4] requires simultaneous tests at arbitrarily many primes. A list of rows each using at most two primes still requires one common representative for all rows.

Paper VII [4, Theorem 1] gives uniform polynomial bit cost in $k+\log n$ at $n\ge S E^{240}$ with its explicit parameters. In particular $B E^{250}$ suffices there, with $\log E=O(\sqrt{k}\log(2k))$. Here the uniform sufficient length uses the maximum of a polynomial multiple of $B$ and a separate $\exp(O(\sqrt{k}\log(2k)))$ term. Its per-sign cost includes an exponential in $\sqrt{k}\log(2k)$. The polynomial query bound near $B$ uses a single checkable string shared by all eligible lengths at that order. The proof does not give a polynomial-time search for this string.

Section and equation numbers restart in each part. Local products, degrees and bounds are defined where used. Theorem numbers run through the paper.

## Part A. A finite test for sign attainment

### 1. The margin and the test

We seek a margin of size
$$
          \frac{\operatorname{poly}(k,\log(2n))}{n}.             \tag{1}
$$
In a representation of the remainder by power-basis coordinates the data use only polynomially many bits at possible orders. One real vector must realize the entire remainder. Some rows in our list can involve two different primes. No individual row involving three or more distinct prime factors is needed at this precision.

Take even $n\ge2$ and $1\le k<n$. In the asymptotic statements the range is (9). For any finite pair the positive conclusion uses only the explicit inequalities in §§2, 3 and 5.

**Theorem 1.** There is an explicit monic polynomial $F$ of degree $O(k^2)$ with roots of unity and a computable rational $\delta$ satisfying (1) at all sufficiently large $n$ in the possible order range. Let $Y=X-1$. Use the following test $\mathcal T(c)$.

* Look for a common remainder modulo $F$ of an integral polynomial $H$ of grade $n-1$, all coefficients odd, divisible by $Y^k$, and a real polynomial $W$ of the same grade with $|W_i|\le c$. Divisibility is required of $H$, so the real moments below $k$ vanish too.
* With prescribed reflection require $H_i=(-1)^k H_{n-1-i}$. One may impose this on $W$ as well by averaging. For the outer implication the prescribed sign is that of the request, even if the actual order is higher.

A word of order at least $k$ with the requested symmetry, if imposed, implies $\mathcal T(1)$. When the finite size guards below pass, $\mathcal T(1-\delta)$ implies exact order $k$, retaining the common remainder. In the unrestricted positive conclusion one may also exclude **both** reflections. Each such pass gives at least $\exp(n\delta/16)$ words, with the corresponding convention. The positive conclusion with no symmetry restriction needs no reflection assumption on the targets.

The test asks whether a lattice coset meets a bounded real linear image on the actual interval and a subspace simultaneously. For the arithmetic data one can use the coefficients of the single remainder, with the required coset computed in §5. It is essential that one real polynomial meet all the conditions. The joint tests in Paper XI illustrate the effect of prescribing different rows on the same interval. The bit bound on the arithmetic data leaves open the cost of search and of the real program. An outer pass with an inner failure remains undecided by these implications. The exponents in the sufficient conditions are large.

**The method.** In the recurrence argument of Paper VI one controls a sequence of phases by a short relation. Here the quantity that matters at a root is the excess of its multiplicity over the requested multiplicity. We first prove the estimate for an arbitrary list monotone on divisors, then bound its cost for the list in §3.

### 2. A finite condition for any list

For now let
$$
        B=\prod_{s\ge1}\Phi_s^{m_s}, \qquad r=\deg B\ge1
$$
with nonnegative integral multiplicities of finite support, $\Phi_1=Y$, and $m_t\ge m_s$ for $t\mid s$. The letter $B$ includes one additional copy of $Y$ when we apply this to $F$. For $s\ne t$ use weights
$$
 w_{st}=\begin{cases}
  \min(1,\varphi(t)/\varphi(s))\log p&
     \text{if the ratio in one direction is a positive power of a prime }p,\\
  0&\text{otherwise.}
 \end{cases}                                                       \tag{2}
$$
Here and below $\varphi(1)=1$. The parameters are computed as follows.

1. Put $C(j)=r2^r(j+r)^r$. Take the first power of two $D\ge\max(2,r,\max\{s:m_s>0\})$ with
$$
                   2^{D}>(1+2(D+1)C(D))^r .
$$
Require $n\ge18D^7$. Define
$$
 W_0=\lceil\log_2(1000nr C(n))\rceil,\qquad E=100rW_0 .
$$
2. For every $1\le s\le D$ put
$$
 A_s=s^{m_s+1}
 \left(\frac{6\max(1,m_s)}{n}\right)^{m_s}
 \prod_{t:w_{st}>0}
 p^{\lceil m_t\min(1,\varphi(t)/\varphi(s))\rceil},
 \quad A=\max(1,\max_s A_s) .                                    \tag{3}
$$
Here $p$ in each factor is from (2). The upward rounding adds at most $\log s$ to the log product, since only smaller neighbors can cost extra.
3. Put
$$
               \Delta=\frac{2^{32}D^{13}A^2 E^3}{n}.              \tag{4}
$$
Require $\Delta\le1$.

**Lemma 1.** Suppose a remainder modulo $B$ has both an odd integral representative and a real representative on the $n$ sites with sup norm at most $1-\Delta$. Then it has at least $\exp(n\Delta/8)$ sign representatives. In the unrestricted case one may count only representatives with neither reflection. For even $n$ one may instead impose either fixed reflection sign on both input representatives and on the output.

#### 2.1. A phase with small weighted energy

Let $V_i$ be the column of $X^i\bmod B$ in increasing powers. Each entry is at most $C(j)$ in absolute value for $0\le i\le j$. Indeed the generating function of a coordinate has denominator the reversed polynomial and numerator of degree $<r$ with entries bounded by $2^r$, from the recurrence and the initial identity columns. The reciprocal denominator has coefficients bounded by $\binom{i+r-1}{r-1}$, by expansion over roots of modulus one.

Use the columns $V_i$, or $V_i+\sigma V_{n-1-i}$ for $i<n/2$ in imposed reflection $\sigma$. Write these as $U_i$ on independent coordinates. Use independent bits of probabilities $p_i=(1+W_i)/2$ there, with $W$ the real representative. The target $a=\sum p_i U_i$ is integral by the odd representative. For $\theta\in[0,1)^r$ write $u_i$ for the centered representative of $\theta U_i$ modulo one with ties chosen arbitrarily. Suppose
$$
            \sum p_i(1-p_i)u_i^2\le E.                            \tag{5}
$$
Extend the errors to the full interval by the required symmetry, if any. Since $p_i(1-p_i)\ge\Delta/4$, in both cases $\sum_{i<n}u_i^2\le8E/\Delta$. The uncentered full phases are $P_i=\theta V_i$ or $\theta(V_i+\sigma V_{n-1-i})$. They are annihilated by $B(S)$ for the forward shift $S$. This uses the inverse pairs of roots with equal multiplicity.

There is a nonzero multiple $L$ of $B$ with degree at most $D$, coefficients $0,\pm1$ and unit ends. Collide subset sums of $V_0,\ldots,V_D$ (at most $(1+2(D+1)C(D))^r$ possible sums) and remove initial zeros, using $B(0)=\pm1$. By monotonicity on divisors, $L(S^b)$ annihilates $P$ for every nonzero integer $b$. Indeed, raising a root to a power can only lower its order by divisibility and does not increase the polynomial degree in a recurrence solution. At a fixed site use all strides of sizes through $\lfloor(n-1)/(2D)\rfloor$ in the longer direction. The linear combination of errors at each stride is integral. Taking distance to the nearest integer bounds $|u_i|$ by the sum of absolute errors at its other sites. Cauchy–Schwarz, at least $n/(4D)$ strides and at most $D$ occurrences of any other index give
$$
       \|u\|_\infty^2\le\frac{4D^3}{n}\sum_{i<n}u_i^2
       \le \frac{32D^3 E}{n\Delta}.
$$
In particular there are no ties, $\|u\|_\infty<1/(1000 E D^5 A)$, and all the integral combinations vanish exactly.

Extend $u$ to the integers by $L(S)$. The relations at strides $1,\ldots,D+1$ persist, since each shifted relation itself satisfies $L$ and vanishes on at least $D$ consecutive sites. A root common to the polynomials $L(X^b)$ at these strides has a repeated power among the first $D+1$, hence has order $\le D$. The difference $u-P$ is integral globally by the unit ends. Its minimal recurrence over the rationals stays minimal over the complex numbers, by the rank of the rational shifts. Use the constant polynomial one for the zero sequence. Take the lcm of $B$ and the minimal annihilator of that difference. This divides the common gcd, so is a product of cyclotomic powers with multiplicities $a_s\ge m_s$, total degree at most $D$.

#### 2.2. The extra orders

If an excess exists choose $s$ maximizing $\varphi(s)(a_s-m_s)>0$ and write $v=a_s-m_s,\ h=a_s-1$. At each primitive $\zeta$ of that order the term $\zeta^i P_\zeta(i)$ in $u$ has degree $h$ and the same top coefficient as in $u-P$. These are the standard independent polynomial solutions of a linear recurrence, or use the nonsingular confluent Vandermonde matrix. The top coefficients are nonzero at all conjugates by minimality and rationality of the integral sequence. Put $\beta_\zeta=h![x^h]P_\zeta(x)$. Then
$$
 |\beta_\zeta|\le \left(\frac{6\max(1,h)}{n}\right)^h\|u\|_\infty .
$$
For each $e\le D$ average the next $se$ sites with weights $\zeta^{-i}/(se)$ at offset $i$ starting at zero, repeating $D$ times. All other frequencies are removed by a geometric sum with a zero at the ratio for their own $e$. The leading coefficient here is preserved and the total length cost is at most $D^4$. Demodulate and use the $h$th difference at stride $\lfloor n/(2h)\rfloor\ge n/(3h)$, or take the constant for $h=0$.

Apply the lcm with one linear factor $X-\zeta$ removed to $u-P$ at zero. The $h$ factors $S-\zeta$ take the top term to $\zeta^h\beta_\zeta$ at zero. The remaining factor from $\Phi_s$ is $(\Phi_s(X)/(X-\zeta))^{a_s}$. This gives the nonzero algebraic integer
$$
        \zeta^h\beta_\zeta\Phi_s'(\zeta)^{a_s}
                  \prod_{t\ne s}\Phi_t(\zeta)^{a_t}.
$$
Here $\Phi_s'(\zeta)$ divides $s$ in the algebraic integers. The log geometric mean of $|\Phi_t(\zeta)|$ over these conjugates is (2), by the cyclotomic resultant [5]. At one this uses $\Phi_{p^j}(1)=p$ and $\Phi_t(1)=1$ for other $t>1$, by factoring $U_t$. Indeed a common root modulo $p$ requires the same $p$-free part of the orders, by separability at that part. When $t=s p^i$, write the higher cyclotomic polynomial as the quotient of $\Phi_{s/p^{\nu_p(s)}}$ at the two successive power substitutions. At $\zeta$ the quotient of derivatives gives $p$ times units locally at $p$ by separability. The opposite case follows by resultant symmetry.

By the maximizing choice, the log cost of other excesses is at most
$$
 \sum_{t\ne s}(a_t-m_t)w_{st}
 \le v\left(\log s+\sum_{p^j\le D}\frac{2\log p}{p^j}\right)
 \le5v\log D.                                                      \tag{6}
$$
For lower orders use the prime factorization of $s$, and for higher ones $\varphi(s)/\varphi(sp^j)\le2/p^j$. The last sum uses $\log(D!)=\sum_{p^j\le D}\lfloor D/p^j\rfloor\log p$. Now $h=m_s+v-1$, so $(6h)^h\le (6m_s)^{m_s}(18D)^{v-1}$ with $0^0=1$, by the derivative of $x\log(6x)$ on $0<x\le D$ and continuity at zero. Taking the geometric mean in the integer bound yields
$$
         1\le \|u\|_\infty A_s D^5 (18D^7/n)^{v-1}<1 .
$$
Thus there is no excess. In particular $u-P$ is an **integral** sequence in the span of $V_i$ with integral coordinates, by its first $r$ entries.

#### 2.3. Probability of the prescribed target

In the integral for the probability of $a$, the integrand is the characteristic function of $\sum_i U_i(x_i-p_i)$ at $\theta$, using $e^{2\pi i x}$. Outside (5) its modulus is at most $e^{-8E}$ by $|\sin(\pi u)|\ge2|u|$ on the centered interval. Inside (5) one can replace the phases by $u_i$ with no change. Indeed the integral correction $u-P$ pairs integrally with the bit means by the odd lift. In the folded case the correction on the whole interval has reflection $\sigma$, so its full pairing with the difference of the real and odd sign representatives is twice the pairing on the independent sites. The full pairing is zero by equality modulo $B$. Half the sum of one and each odd representative entry is integral, also on the independent sites. This proves the claimed centering.

The real part is nonnegative inside. For one centered Bernoulli factor the real part is at least $1-20p_i(1-p_i)u_i^2$ and the imaginary part has absolute value at most $42p_i(1-p_i)|u_i|^3$ by Taylor's inequality. Its argument is thus at most $100p_i(1-p_i)|u_i|^3$ in absolute value, and the sum of these bounds is $<1/10$. The cube $0\le \theta_j\le2^{-W_0}$ lies in (5) with real part at least $1/2$ by the column bound, since $|\theta U_i|\le2/(1000 n)$. By Fourier inversion the probability is at least $2^{-rW_0-1}-e^{-8E}\ge2^{-E}$. A single assignment has probability at most $\exp(-n\Delta/4)$. In the unrestricted case each of the two reflections has probability at most $\exp(-\lfloor n/2\rfloor\Delta/2)$ from the independent pairs. Subtracting both costs less than half the lower probability by (4). Dividing the remaining probability by the largest single probability gives at least $\exp(n\Delta/4-(E+1)\log 2)\ge\exp(n\Delta/8)$ by (4). This proves Lemma 1.

### 3. Choosing the actual list

Let $n\ge2$ be even, $1\le k<n$, $h=\log n$ and $\ell=\log(2k)$. Put $c_q=k\log p/\varphi(q)$ at a prime power $q=p^a>1$. Take
$$
      b_q=\max\{0\le j\le k:n^j/j!<\exp(c_q)\}.
$$
Every sign word of the requested order is divisible by
$$
                      P=Y^k\prod_q\Phi_q^{b_q}.                    \tag{7}
$$
In fact, if its first nonzero Taylor coefficient at a primitive $q$th root has degree $j<b_q$, that coefficient is divisible there by $Y^k$ evaluated at the root, by first factoring out $Y^k$. Its absolute value at each conjugate is at most $\binom{n}{j+1}\le n^{j+1}/(j+1)!$. Taking the norm contradicts the strict inequality, using monotonicity through $k<n$. This is the basic forcing argument of Paper VI §4. $P\mid 1+\cdots+X^{n-1}$ modulo two is an immediate rejection test if it fails.

Use $F=Y^k\prod_{s>1}\Phi_s^{m_s}$ with the following list, and $B=Y F$ in §2.

* Include each prime power $q$ with $c_q\ge\ell$. Give it multiplicity $1$ if $b_q=0$, and $b_q+2$ if $b_q>0$.
* For different bases include $s=p^i q^j$ with multiplicity one just when
$$
   b_{p^i}\frac{\log q}{\varphi(q^j)}
      + b_{q^j}\frac{\log p}{\varphi(p^i)}\ge\ell.                 \tag{8}
$$
Here $p,q$ are primes. Include no others.

Impose $n\ge(2k)^4$ as a convenient additional guard. Then $b_q\le 2c_q/h$, and a positive $b_q$ forces $c_q>h$. For (8) the left side is at most $4c_{p^i}\log q/(h\varphi(q^j))$, and also at most the symmetric bound. Thus both constituent powers are on the list. The left side decreases weakly at higher powers of either base. Monotonicity on divisors holds for $B$, including at 1 since $b_q<k$ and $b_q+2\le k+1$ for positive $b_q$. Every listed prime power has base $\le 2k$ by monotonicity of $\log p/(p-1)$, hence $\varphi(q)\le k$ and $q\le 2k$ when $q$ denotes the power. The instructions are finite, using integer powers for every log comparison.

In a pass at $c\le1$, $H$ is divisible by $P$ automatically. In the proof of (7) apply integrality and divisibility at one to $H$ and the coefficient bound to $W$, whose Taylor data agree to the required degrees. There are at most two free degrees at any prime power in $F$ after (7), at most one at any mixed order. The second allowed degree above a forced block simplifies the estimate. It is not asserted to be necessary. For $k=1$ the guard still allows the single order two with multiplicity one.

### 4. The cost of the list

For the uniform asymptotic estimates it suffices to take
$$
            k=O(h^2/\log(2h)),\qquad h\to\infty .                   \tag{9}
$$
This includes every possible positive order. Indeed $p^k>n^{p-1}$ implies $\Phi_p$ divides the word by (7), whence odd $p$ divides $n$ by reduction modulo two. For $k>4h^2/\log(2h)$ this would hold for all odd primes up to $2h$, impossible eventually by the prime number theorem [6]. No asymptotic rejection is required in the finite procedure. One can first check just those primes with an integer ceiling in place of $2h$, testing the strict inequality directly. Also $n\ge(2k)^4$ eventually in (9).

We show
$$
              r=O(k^2),\qquad \log A=O(\ell).                     \tag{10}
$$
The sum of degrees of single copies on the prime-power list is $O(k^2)$. The extra copies cost $O((k/h)\sum_{p^j\le2k}\log p)=O(k^2/h)$ using $\sum_{p^j\le x}\log p=O(x)$. By (8) and $\varphi(s)\ge s/4$ at two bases, every mixed order is $O(k\ell/h)$, so even summing all integers through that limit costs $O(k^2)$ in degree. Thus $\log D=O(\ell)$ by the collision bound in §2, since the base-two logarithm on its right is $O(r^2\log(D+r))$.

For (3) write $R_s=\sum_{t\ne s}m_t w_{st}$ including $m_1=k+1$. The ceiling convention implies
$$
   \log A_s \le R_s-m_s h+m_s\log(6\max(1,m_s))
                        +(m_s+2)\log s.                           \tag{11}
$$

* At one, $R_1=O(k+(k/h)\ell^2)$ by summing $\log p$ through $2k$ and the contributions of $b_q\le2c_q/h$ on each chain. Here $\sum_{p\le x}\log p/p=O(\log(2x))$. Thus (11) is eventually negative.
* At $s$ with at least three bases only smaller neighbors can contribute, and only from the simple mixed orders. Their total is at most $\log s$.
* At two bases, the two full one-base parts give precisely the left side of (8) plus $O(\log s)$. The neighboring simple mixed orders contribute $O(\log D)$, summing over powers of the same two primes. If $s$ is absent this totals $O(\ell)$ by failure of (8). If present the left side of (8) is $O(k/h)=o(h)$, absorbed by $-h$.
* At $s=p^i$ the contribution from 1 is $c_s+O(1)$. The other powers of $p$ give
$$
              O(\ell+(c_s/h)\log(2s)).                            \tag{12}
$$
Indeed the bounded extra copies contribute $O(\log D)$ along the chain. For the $b$ terms each lower power contributes at most $2(c_s/h)\log p$, with the higher ones bounded by the geometric series. The mixed neighbors must be $s q^j$ satisfying (8), hence
$$
     \varphi(q^j)\le 4(c_s/h)\log q/\ell \le 4c_s/h.
$$
The contribution of all such neighbors is $O(c_s/h)$ by summing $\log q$ through $8c_s/h$. If $s$ is absent then $c_s<\ell$, so in particular (12) is $O(\ell)$. If $s$ has one copy, $b_s=0$ gives $c_s\le h$, enough in (11). If $m_s=b_s+2$, maximality in the definition of $b_s$ gives $c_s\le(b_s+1)h-\log((b_s+1)!)$. This factorial cancels $m_s\log(6m_s)$ up to $O(m_s+\log(2m_s))$. The remaining cost is
$$
          -h+O(\ell+(c_s/h)\log(2s))=-h+O(\ell+k/h).
$$
Here $\log p\log(2p^i)/\varphi(p^i)$ is bounded absolutely. This is negative eventually.

All estimates in (10) follow. In particular (4) has the claimed scale. The effect of (8) is specific. A large number of copies forced at a small prime power can raise the neighbor cost of a **mixed** order far above $\log k$, even when the latter has no forced zero. For instance at 6 the two immediate contributions are $b_2\log(3)/2$ and $b_3\log 2$. At the scale $k\asymp h^2/\log h$ they grow faster than $\ell$. After the simple copies in (8) are inserted, the cost of the return contribution to an original prime power remains within (12).

### 5. Exact order and implementation

Use $\delta=2\Delta$ with $B=Y F$. Require $\delta\le1$ and the guards of §§2–3. Put
$$
   g=(F/Y^k)(1)=\prod_{p^j}p^{m_{p^j}},
   \quad Z=\lfloor n/(4k)\rfloor,\quad R=\lceil n/4\rceil .
$$
Also require
$$
        \sum_{s>1}m_s(s-1)\le n/4,\qquad
        4g 2^k/(R Z^k)\le\Delta .                                \tag{13}
$$
These are explicit. The first left side is polynomial in $k$. The logarithm of $g$ is $R_1$ from §4, so (13) holds eventually by (9)–(10), including at bounded $k$. All size conditions hold for all sufficiently large $n$ and all $k$ in (9).

Suppose $\mathcal T(1-\delta)$ passes. Write $H,W$ for the odd and real vectors. Use the specified reflection for both if required. Change $H$ by a multiple of $2F$, also adding its signed reversal at grade $n-1$ with prescribed reflection. The coefficient of $Y^k$ in expansion at 1 changes by steps $2g$ or $4g$ since the required sign is $(-1)^k$. Choose a nonzero coefficient at distance at most $4g$ from the real one. Every lower coefficient is still zero and all nonidentity rows are unchanged.

For $U_t=1+X+\cdots+X^{t-1}$ the real polynomial
$$
       \frac{U_R}{R}\,(X^Z-1)^k
                   \prod_{s>1}\left(\frac{U_s}{s}\right)^{m_s}
$$
has degree $<n$, is divisible by $F$, and has Taylor coefficient $Z^k$ at degree $k$. Its sup on coefficients is at most $2^k/R$ by convolution. It can be averaged with its signed reversal without changing that Taylor coefficient. Scale it and add it to $W$ to correct the discrepancy at a sup cost at most $\Delta$ by (13). The modified pair agrees modulo $B$. Lemma 1 now gives all positive conclusions of Theorem 1. Necessity follows by taking $H=W$ equal to the sign word. This argument proves exact order even at margins below the size of ordinary fluctuations.

For the integer test it suffices to intersect the real remainder image with the odd coset modulo $F$ and the subspace of remainders divisible by $Y^k$. Divisibility is independent of the representative. In the unrestricted case the coset is simply the remainder of $U_n$ plus twice the full integer lattice, by the first $\deg F$ monomials. In prescribed reflection take as center the image of the word with first half positive and second half of sign $(-1)^k$, and add twice the lattice of independent folded columns. This lattice is generated by the first $\deg F$ columns, since both sequences in each column satisfy the same monic integral recurrence and $n/2\ge\deg F$. In particular no representative problem in a mixed quotient is being suppressed. Testing membership by integer elimination, forming the required columns and geometric sums by binary powering and bounding the real remainder by $n C(n)$ use only polynomially many bits in $k,\log(2n)$. This bit bound does not count the real interval LP as small. All size and cost comparisons in the guards can be made with integers, clearing exponents or denominators.

## Part B. Deleting a mixed order

### 1. Statement

Use $F,b_d,m_d$ of Part A §3. In this part $r$ denotes a new size parameter.

Fix any two distinct prime powers $P=p^a$ and $Q=q^b$ with different bases and positive exponents, numbered so $q$ is odd. Write $s=PQ$, $c=\log p/\varphi(P)$, $Y=X-1$ and fix $0<\gamma<2c$. Let $r$ tend to infinity through even integers. Put
$$
       k=\varphi(Q)(r+1/2)r^2,\qquad
       L=\lfloor r^{3/2}\rfloor,\qquad
       \tau=e^{\gamma r}/n .                                       \tag{1}
$$
Take the least $n\ge q^{r^2}$ divisible by
$$
       \operatorname{lcm}(1,\ldots,L)\,(2pq)^{10\lceil\log_2(2k)\rceil}.
$$
Thus $h=\log n=r^2\log q+o(1)$, since the grid spacing is $\exp(O(L\log L+\log k))=o(q^{r^2})$. The full list $F$ of Part A at these parameters includes $\Phi_s$ with multiplicity one eventually.

**Theorem 2.** Delete just $\Phi_s$, putting $D=F/\Phi_s$. For all sufficiently large $r$ there are two prescribed remainders $H_0,H_1\bmod D$ with the following properties.

* Both have odd integral representatives on $[0,n)$ divisible by $Y^k$ and real representatives there with coefficients in $[-1+\tau,1-\tau]$. This margin beats every fixed polynomial in $k,\log n$ divided by $n$.
* They agree everywhere on the list except at order $Q$ of the root. There the first change is at Taylor degree $b_Q=r$, immediately above the forced zeros.
* $H_0$ is attained by sign words of **exact** ordinary order $k$, including words with neither reflection. $H_1$ is impossible for signs, even after dropping its last Taylor coefficient at each primitive $Q$th root, i.e. testing only modulo $D/\Phi_Q$.

If $p=2$ the same assertion holds, with possibly different $H_1$, when $D$ includes **only** the prime powers from $F$ and $Y^k$. For example one can keep all the pure powers, all their forced derivatives, both possible free degrees at each forced power, and the full zero requirement at one, and still prescribe an impossible remainder. The prime-only case uses the stated grid with $p=2$, for example $s=6$. Linear feasibility with polynomial-over-length slack on those rows is insufficient for retaining them. It does not show that the full yes/no test for a length needs those mixed rows when one may change the prescription.

The example uses a high frequency that fixes almost every sign outside one digit class. The free class is large and can pay for a change at the first free derivative. On that same class evaluation at the missing mixed root is already a combination of lower orders. A resultant then forces more changes **outside** the class than the prescription allows.

### 2. Two arithmetic facts

At each order $d=\ell^j$ with $\ell$ prime write $c_d=k\log\ell/\varphi(d)$. In the present range
$$
        b_d=c_d/h+O(1),\qquad b_Q=r,\qquad
        b_P=\frac{\varphi(Q)\log p}{\varphi(P)\log q}r+O(1).        \tag{2}
$$
Indeed $b_d\le 2c_d/h=O(r)$, and $\log((b_d+1)!)=O(r\log r)=o(h)$ in the definition of Part A §3. In particular (8) there holds at $s$. By (8) of Part A and $\varphi(d)\ge d/4$ at two bases, all listed mixed orders are $O(k\log(2k)/h)<L$ eventually. All prime powers above $L$ have $c_d=o(h)$ and multiplicity one if listed.

At an order $d$ with $m_d=1$ the permissible change $2F/\Phi_d$ times an integer polynomial changes its evaluation by the ideal $2(F/\Phi_d)(\zeta_d)\mathbb Z[\zeta_d]$. This ideal contains twice the integer
$$
      K_d=\prod_{t:w_{dt}>0}
          \ell^{\lceil m_t\min(1,\varphi(t)/\varphi(d))\rceil},      \tag{3}
$$
using Part A (2) with the ratio base $\ell$, and multiplicity $k$ at 1. We use the ring of integers $\mathbb Z[\zeta_d]$ [7]. To justify the containment, for a larger neighbor $t=d\ell^j$ the evaluation is $\ell$ times a unit by §2.2 of Part A. For a smaller neighbor write $d=u\ell^v$ with $\ell\nmid u$. At every prime above $\ell$, in valuation normalized by $\nu(\ell)=1$, evaluation of $\Phi_{u}$ at a primitive $d$th root has valuation $1/\varphi(\ell^v)$. In the factorization over the $u$th roots only the one matching the prime-to-$\ell$ part contributes. For $\Phi_{u\ell^i}$, $0<i<v$, use the quotient of successive substitutions, giving $\varphi(\ell^i)/\varphi(\ell^v)$. The one-base formula used here follows by multiplying $1-\eta$ over primitive conjugates of an $\ell$-power root, all associates by geometric sums. There are no other prime factors by the resultant. This proves (3).

We will use
$$
             \log K_d=o(h)\quad (d>L\text{ a listed prime power}). \tag{4}
$$
In Part A (11)–(12) the terms here are bounded by $c_d+O(\log(2k)+(c_d/h)\log(2d))$ before including any self-derivative cost. This gives (4).

### 3. Pinning the complement of a digit

Write $P_0=P/p$. For odd $p$ let $J$ be the sites with $\lfloor i/P_0\rfloor\equiv0\bmod p$. For $p=2$ let $J$ be the sites with $P\mid i$. Write $v=p$ or $P$ respectively, so that $J$ has density $1/v$. Define a periodic function $f$ that is zero on $J$, a sign elsewhere, with only primitive frequencies of a single listed order $t\ne s$. We want $m_t=1$ and $\log K_t=O(\log(2k))$.

* If $p=2$, let $Z$ be the largest power of two with $c_Z\ge\log(2k)$. Thus $Z\asymp k/\log(2k)$ and $Z/2$ is a multiple of $P$. Take $t=Z$ and put $f(i)=1_{i\notin J}(-1)^{\lfloor 2i/Z\rfloor}$. This changes sign under the half-period shift. The claims on $t$ follow from $c_Z<2\log(2k)$, (3) and Part A (12).
* If $p$ is odd let $Z$ be the largest power of two for which $t=PZ$ passes the mixed test in Part A (8). Then $Z\asymp r/\log(2k)$. In fact (2) and the upper bound on $b_Z$ give upper cost $O(r/Z)$, and the summand $b_P\log 2/\varphi(Z)$ gives lower cost $\gg r/Z$. At this $t$ formula (3) costs $O(\log(2k))$ by the two-base estimate of Part A §4, since both terms in Part A (8) sum to $O(r/Z)=O(\log(2k))$. On the digit $\lfloor i/P_0\rfloor\bmod p$ use zero at zero and equal numbers of plus and minus on the remaining digits. Multiply by $(-1)^{\lfloor 2i/Z\rfloor}$. The first factor has zero sum on each fiber modulo $P_0$, the second changes sign on its half shift. Thus their product has only primitive order-$t$ frequencies.

In both cases $t\mid n$. On the interval the projections of $f$ onto every order dividing $s$ vanish. These claims are exact since $n$ is divisible by both periods. Set
$$
        u=2K_t\left\lfloor\frac{(1-2\tau)n}{2tK_t}\right\rfloor,
        \qquad \alpha=tu/n.
$$
Then $1-3\tau\le\alpha\le1-2\tau$ eventually, by (1).

### 4. A common prescription and the change

Build an odd integral polynomial $H_0$ with the following data on $F$.

1. First prescribe zero at 1 through degree $k-1$, at every included order through $L$, and at every listed power of $2,p,q$ with all its included derivatives. This includes order $s$ and the place $t$ reserved in §3. For this, take the indicated subproduct of $F$. It divides $1+\cdots+X^{n-1}$ modulo two. All odd parts divide $n$ and the multiplicity at each root in characteristic two is at least $2^{\nu_2(n)}-1$, greater than the degree of $F$. Subtract the integral monic remainder of the all-ones vector by that subproduct. This leaves an odd polynomial with the prescribed zeros.
2. At every remaining order $d$ (a prime power above $L$ with base different from $2,p,q$) change the value to one of size $e^{o(h)}$ at all conjugates. By (3) one may reduce each coefficient in its integral power basis modulo $2K_d$, using (4) and $d\le 2k$. Each change leaves all the other data on $F$ alone.
3. At $t$ assign exactly $u\sum_{x<t} f(x)\zeta_t^x$ by (3). These are the evaluations of $\alpha f$ on the interval.

In particular $H_0(\omega)=0$ for primitive $s$th roots $\omega$ since $s\ne t$. When needed, restore grade $n-1$ after any changes by writing the lift as the all-ones vector plus twice a polynomial and reducing the latter modulo $F$. The changes below act on these remainders. No condition on an unlisted evaluation of a reduced polynomial is inferred from its previous value. Reduction does not disturb the prescribed zeros.

For the bad target let $D$ be either list in Theorem 2. Write $A_0=D/\Phi_Q^2,\ A_1=D/\Phi_Q$. Prescribe
$$
              H_1=H_0+2A_0 V+2A_1 V',                             \tag{5}
$$
where $V,V'$ are integral. We require $V(\zeta_Q)$ to be a unit. Choose both so the two changed Taylor coefficients at $\zeta_Q$ have absolute values at most
$$
                   \exp(c_Q+O(r+\log(2k)))                        \tag{6}
$$
at every conjugate. For $A_0$ the first coefficient at degree $r$ has ideal generated by
$$
       \Phi'_Q(\zeta_Q)^r\prod_{\substack{d\ne Q}} \Phi_d(\zeta_Q)^{m_d(D)} ,
$$
where $m_d(D)$ denotes the multiplicity in $D$. This ideal has a generator of size (6) at every conjugate. Contributions on the $q$ chain and at one are powers of $1-\zeta_Q$, since $\Phi'_Q$ divides $Q$ and $q$ is totally ramified. All different-base contributions are either units or rational primes times units as in §2. Extract full factors of $q$ leaving a power of $1-\zeta_Q$ below the fixed $\varphi(Q)$. The mean log cost at one is $c_Q$, the derivative contributes $O_Q(r)$, and the other factors contribute $O(r+\log(2k))$ by Part A (12) and the mixed-neighbor bound in Part A §4. Choose $V$ representing the required unit multiplier. The second coefficient may now be very large. The first coefficient of $A_1$ at degree $r+1$ generates an ideal with the same bound, containing a rational integer within that bound by rounding up the last power of $1-\zeta_Q$. Use $V'$ to reduce the second coefficient in the integral power basis. This proves (6). Again an odd length-$n$ representative exists by reducing the change modulo $D$.

The choice at $Q$ has a special effect at $s$. The algebraic integer $\Phi_Q(\zeta_s)$ lies in every prime over $p$, since reduction gives a primitive $Q$th root. At these primes $V(\zeta_s)$ remains a unit. Indeed a polynomial representing the inverse at $\zeta_Q$ gives a product with $V$ of the form $1+\Phi_Q R$ for $R\in\mathbb Z[X]$. It suffices to reduce modulo each prime ideal over $p$. No identity modulo the full ideal $(p)$ at $\zeta_s$ is required.

### 5. Real representatives with slack

For $H_0$ work on **all of** $F$. For $H_1$ use $D$. In either case use the normalized coordinates
$$
          T_{z,j}(H)=n^{-1}\sum_{i<n}H_i z^i L_j(i/n),             \tag{7}
$$
where $z$ runs over the roots, the index $j$ is below the listed multiplicity, and $L_j$ is the degree-$j$ orthonormal shifted Legendre polynomial on $[0,1]$ [8]. These are equivalent to the remainder by triangular change of basis. Besides the place $t$ with its value already assigned, the only nonzero coordinates are among the following.

* At the large powers of §4 step 2 there are just the values, of normalized size $n^{-1+o(1)}$.
* For $H_1$ there are the two degrees $r,r+1$ at the primitive $Q$th roots, of normalized size at most $n^{-1/2+o(1)}$. Indeed by (6) and (2) the bound is
$$
        n^{-r-1}\exp(c_Q+O(r\log(2r)))=n^{-1/2+o(1)}.
$$
Only monomials of degree at least $r$ in $L_j$ can see the change. The coefficient sum in absolute value is $\exp(O(j+\log(2j)))$ by the shifted Legendre formula, obtained by differentiating $x^j(x-1)^j$ exactly $j$ times and multiplying by $\sqrt{2j+1}/j!$. Converting powers to binomial polynomials costs at most $(j+1)^{j+1}$ per term by counting surjections.

Call the displayed coordinate list $\mathcal A$. Form the real vector
$$
       w_i=\alpha f(i)
          +v\,1_J(i)\sum_{(z,j)\in\mathcal A}
                         T_{z,j}(H)\,\overline z^{\,i}L_j(i/n).     \tag{8}
$$
The sum is real by conjugate symmetry and costs $o(1)$ on $J$. Elsewhere the sup is $\alpha$. The normalized errors in **every** coordinate are $k^{O(1)}/n$. To see this, first evaluate a period mean times a continuous integral. For $\alpha f$ this gives exactly the target at $t$ and zeros elsewhere. For each summand in (8) the factor $v1_J$ has constant component one and all its frequencies divide $P$. The constant component gives the required coordinate by orthonormality. A nonconstant component shifts a large power from §4 step 2 to a mixed order larger than $L$, which is absent. It shifts a primitive $Q$ frequency to a mixed order which is either absent or **simple**. The latter sees only the integral of $L_j$ with $j=r,r+1$, hence zero. This last point is why the prescription at $Q$ changes a derivative rather than its value.

For the actual error, all pairwise periods are polynomial in $k$, the number of terms is polynomial in $k$, and the polynomial sup norms and variations are polynomial as well. For detail, $\|L_j\|_\infty\le\sqrt{2j+1}$ [8]. The variation of a degree-$a$ real polynomial $R$ is at most $2a\|R\|_\infty$ by splitting at critical points. For a sequence of period $b$, bounded in modulus by one, the partial sums after subtraction of its mean are bounded by $2b$. Summation by parts thus bounds the error in replacing its normalized sum weighted by $R(i/n)$ by its period mean times $\int_0^1R$ by
$$
       \frac{(2b+1)(\|R\|_\infty+\operatorname{Var}R)}{n}.
$$
The last unit covers the Riemann sum error. Apply this also to products of two basis rows, conjugating the second. The Gram matrix for (7) is the identity up to entrywise $k^{O(1)}/n$. Its dimension is polynomial in $k$, so eventually the error has maximum absolute row sum below $1/2$. Multiply the residual coordinates by the inverse Gram matrix and synthesize with the conjugated rows. The coefficients have size $k^{O(1)}/n$ and respect conjugation by uniqueness. The correction is therefore real and its sup norm is $k^{O(1)}/n=o(\tau)$. This proves both asserted real passes. On $H_0$ the margin exceeds that of Part A, so it actually gives signs at exact order $k$, with the whole $F$ remainder fixed. In particular these lengths are feasible.

### 6. The incompatible value

Suppose a sign word $W$ agrees with $H_1$ modulo $D/\Phi_Q$. It agrees with $H_0$ at $t$. Taking the dot product with $f$ shows
$$
  \sum_{i\notin J}|W_i-f(i)|=(1-\alpha)(1-1/v)n\le 3e^{\gamma r}.    \tag{9}
$$
This uses only the frequency support of $f$ and $H_0$'s prescription at $t$.

Fix a primitive $s$th root $\omega$. On $J$ the value $\omega^i$ is determined by $i\bmod s/v$. At odd $p$ each parent label modulo $P_0$ has exactly one selected child and $\gcd(P,Q)=1$. At two there is only one possible label modulo $P$ and one needs only $i\bmod Q$. Extend this function periodically to all sites as $g_i$ of modulus one and period $s/v$. All divisors of $s/v$ occur on the tested list, including in the prime-only variant since there $s/v=Q$. Thus $W$ has zero values at all those roots, including at 1. Indeed $r\ge1$ and (5) leaves those values zero. Also $f$ sums to zero against $g_i$ and against $\omega^i$. Consequently
$$
       |W(\omega)|=\left|\sum_i (W_i-f(i))(\omega^i-g_i)\right|
                    \le 6e^{\gamma r}.                            \tag{10}
$$

On the other hand $H_0(\omega)=0$. Monic division and (5) imply for an integral polynomial $U$
$$
 W(\omega)=2A_0(\omega)
              \left(V(\omega)+\Phi_Q(\omega)U(\omega)\right).
$$
Here the factor two uses that both words are odd and $D/\Phi_Q$ is monic, so the integral quotient of their difference has even coefficients. The bracket is nonzero by the reduction at $p$ in §4. In the variant using only prime powers, $t$ is itself a power of two and both $P,Q$ remain in the list. Take the geometric mean of absolute values over the conjugates. By the resultant formula, even just the factors $\Phi_Q^r$ and $\Phi_P^{b_P}$ of $A_0$ give lower bound
$$
          2\exp\left(r\frac{\log p}{\varphi(P)}
                   +b_P\frac{\log q}{\varphi(Q)}\right)
                    =\exp(2cr+O(1)).
$$
The other factors and bracket are nonzero algebraic integers and cannot reduce this mean. This contradicts (10). It also explains why the sign word obtained from $H_0$ cannot be transferred to the nearby analytic prescription by the ordinary rounding argument.

## Part C. A fixed set of correcting signs

### 1. The input and result

The sign count in Part A does not give a procedure for finding one of the words. We now construct signs from a short relation, the same one at all dilations. First we treat the data common to those dilations. Part D will extend a given set of data to that space.

Let $L\in\mathbb Z[X]$ have degree $d\ge1$, coefficients in $\{-1,0,1\}$, $L(0)=1$ and $L(1)=0$. Use the monic gcd
$$
          G=\gcd_{1\le b\le d+1} L(X^b),\qquad r=\deg G.
$$
Write $V_i$ for the column of $X^i\bmod G$ in the power basis, for arbitrary integers $i$. The roots of $G$ have order at most $d$. Indeed among the first $d+1$ powers of any root two must coincide. Multiplicities are nonincreasing under passage from a divisor to a multiple. To see this, at order $s$ the multiplicity is the minimum over **all** powers of that root of the multiplicity in $L$, since $s\le d$. All shifts are integral and invertible and every $L(X^b)$ with $b$ a nonzero integer annihilates the columns. In particular $1\le r\le d$.

The following generous bounds make the construction finite. Choose a prime $d<q\le2d$, taking 2 at $d=1$, and put
$$
 \begin{split}
 N&=32(d+1)^6,\quad M=qN+1,\quad C=M+2d^2+2d,\\
 J_0&=2d C M,\qquad J=J_0(1+\lfloor\log_2 n\rfloor).
 \end{split}                                                     \tag{1}
$$
Call $a\in\mathbb Z^r$ odd on the interval if $a\equiv\sum_{0\le i<n}V_i\bmod 2$ coordinatewise. We use $n\ge N+1$, so this is precisely the coset of odd integral representatives.

**Theorem 3.** If $n\ge 16d^2(J+1)$ there is a set $S\subset [0,n)$ of at most $J$ sites depending only on $L,n$, with the following property. For every odd $a$ on the interval,
$$
  a\in\sum_{i\notin S}[-1,1]V_i
     \quad\Longrightarrow\quad
  a=\sum_{i<n} f_i V_i,\qquad f_i\in\{-1,1\}.                     \tag{2}
$$
All indices here and below are integers. The hypothesis on the left holds in particular if $a$ has a real representative on the full interval of sup norm at most
$$
                           1-8d^2 J/n.                            \tag{3}
$$
Given $L$, finding such signs costs a deterministic polynomial number of bit operations in $d,n$, including solving a rational linear program if needed. The set serves all the targets in (2), and it corrects every discrepancy $2v$ with $v\in\mathbb Z^r$ admitting a real representation on the interval of $\ell^1$ norm at most $r$. Rounding a vertex on the exterior gives such a discrepancy. Arbitrary exterior sign choices need not do so. The statement specifies no fixed values on $S$.

There is an erasure version. Declare $b$ sites unavailable and assign any signs to them. Assume $n\ge16d^2(J+b+1)$. Choose $S$ outside the declared set. Use (2) on the other sites with the prescribed contribution subtracted from $a$. A full real representative with slack $8d^2(J+2b)/n$ suffices for every such prescription. One can in particular force neither reflection by prescribing one equal and one unequal pair.

This is an integer lifting result for actual moments. For example $L=(1-X)^2(1+X)$ gives $G=L$, including the simple alternating value alongside two ordinary moments. With only one copy of $1-X$ the result specializes to a count problem. A construction requiring a zero of high order at one is given in Part E. Variables of the real program need not be held close individually in the answer.

### 2. Two facts about the columns

#### 2.1. Rounding in the kernel

On any $M'$ consecutive sites, $N\le M'\le M$, all the shifts of $L(X^b)$ for $1\le b\le d+1$ fitting on the interval span the real kernel of the column matrix. Indeed a row orthogonal to these shifts satisfies the recurrence $L$ and extends to the integers. For each of the $b$ the putative relation is itself an $L$-sequence, zero on at least $M'-d(d+1)\ge d$ consecutive sites. It is zero throughout. Bézout over the rationals now gives the recurrence $G$. Its rows have dimension $r$ by the initial $r$ values and are precisely the span of the coordinate rows of $V$. This proves the assertion. Consequently, for $u\ge0$, on the sites
$$
                            i q^u,\quad 0\le i<M'                 \tag{4}
$$
the kernel is the same. In the quotient over the rationals substitution of $X^{q^u}$ for $X$ is invertible. It permutes each primitive root set and preserves multiplicity, since $q$ is prime to every order and the power map is unramified at those roots. For constant $u$ or varying $u$, the first $r$ columns in (4) are also a basis of the **integer image** there. Each other column is an integral combination of these by the monic recurrence.

In particular any vector in this integer image having a real representation on (4) of coefficient sup at most $2d^2+2d$ has an integral one there of coefficient sup at most $C$. Compute one integral representation on the first $r$ sites. Express its difference from the real one in a linearly independent subset of the displayed kernel generators, round the coordinates to nearest integers, and subtract that integral combination. At most $M$ columns of height one are used. No assertion about a basis of the kernel over the integers is needed.

#### 2.2. Sampling a long interval

Take
$$
        U=\left\lfloor\log_q((n-1)/N)\right\rfloor,\quad
        R=(n-1)/q^U\in[N,qN).
$$
Every $V_i$, $0\le i<n$, has a real representation of $\ell^1$ norm at most $2r$ on the sites $j q^U$ with $0\le j\le R$. Use $M'=\lfloor R\rfloor+1$ at this last scale and $M'=M$ at earlier scales, all of which fit since then $q^{u+1} N\le n-1$.

In fact for a real functional $\lambda$ write the ordinary recurrence expansion at integer $i$ as
$$
             \lambda V_i=\sum_z z^i P_z(i/q^U)
$$
over the distinct roots of $G$, with degrees less than their respective multiplicities. Put $H=\max_z\sup_{[0,R]}|P_z|$. Markov's inequality [9] gives $\sup|P_z'|\le 2d^2 H/R$ by taking a real rotated part at each evaluation. For fixed $z$ and real $x$ in this interval, take consecutive integer sample indices starting at an integer within one of $x$ and running toward the long side. Average the samples after multiplication by $z^{-j q^U}$. Use the convolution of uniform index offsets $0,\ldots,h-1$ with $h$ the order of $(w/z)^{q^U}$, one factor for each $w\ne z$, reversing offsets when needed. The offsets span at most $d^3$, so fit on that side. The average with every polynomial frozen at $x$ equals $P_z(x)$ by character cancellation. The error is at most
$$
                   d(1+d^3)2d^2 H/N\le H/2 .
$$
Thus $H\le2\max_{0\le j\le R}|\lambda V_{j q^U}|$. The claimed representation follows by separation of the symmetric convex hull. Only rational linear programs on the column matrices are needed to obtain such representations.

### 3. Integer changes on a logarithmic number of progressions

Let $v\in\mathbb Z^r$ have a real representation on the original interval of $\ell^1$ norm at most $r$. We claim
$$
                v=\sum_{u=0}^U\sum_{0\le i<M'_u}
                              c_{ui} V_{i q^u},
           \qquad c_{ui}\in\mathbb Z,\quad |c_{ui}|\le C .         \tag{5}
$$
The $M'_u$ are as at the end of §2. Repetitions of a site at different scales are allowed. The claim is about an integral residual, even if none of its short representations is integral at first.

Take $v_0=v$. At each $1\le u\le U$ express the **original** $v$ on the first $r$ columns at scale $u$ and round the real coordinates independently to get $v_u$. Thus $v_u-v$ has coefficients of absolute value at most $1/2$ on those sites. For $0\le u<U$, the difference $v_u-v_{u+1}$ belongs to the integer image at scale $u$. Its real representation obtained by subtracting the two rounding errors has norm at most $r$ in $\ell^1$, since the first $r$ sites of the next scale are among the present sites. At the final scale, $v_U$ lies in its integer image and has a real representation of norm at most $2r^2+r/2$ by §2.2. The same is true if $U=0$. Apply §2.1 to each difference and to $v_U$, then telescope. This proves (5). No denominator from an inverse power substitution needs to be a unit in the integers.

### 4. Fitting the correcting signs

For each occurrence of $j=i q^u$ in (5), prepare $2C$ disjoint sets of sites, also disjoint across occurrences. The set for one copy consists of
$$
                 j+ab,\quad 1\le a\le d,\quad L_a\ne0             \tag{6}
$$
for a chosen nonzero integral stride $b$. With signs $-L_a$ on the set, its contribution is $V_j$, and negating them gives $-V_j$. The sites $j$ themselves need no protection. A set may even contain an anchor of another set. What matters is disjointness of the actual sites in (6). The union has size at most $J$.

At any site $j$, the longer direction allows at least $n/(4d)$ nonzero strides in the interval, by taking the initial segment of lengths up to $\lfloor(n-1)/(2d)\rfloor$. Excluding any collection of $J+b_0$ sites forbids at most $d(J+b_0)$ strides, where $b_0$ now denotes the number of initial prescriptions. Under the assumed bound on $n$, at least $n/(8d)$ choices remain. Select greedily in fixed order avoiding all previously used sites and all prescriptions. This constructs $S$ before examining $a$. Averaging (6) over the allowable strides for a given $j$ avoiding the **entire** union and the prescriptions represents $V_j$ on the exterior with coefficient sup at most $8d^2/n$, since one receiving site occurs at most $d$ times. Thus the loss of all terms on $S$ in a full real representation, and any change at the prescribed sites, can be compensated on the exterior at sup cost at most $8d^2(J+2b_0)/n$. This proves (3) and its stated extension.

Take a vertex of the exterior real program, keeping prescriptions fixed, with at most $r$ entries strictly between the two bounds. Round these to nearest signs. The remaining discrepancy divided by two is a vector $v$ as in §3. It is integral since at each occurrence in (5) the $2C$ copies together have contribution zero modulo two. The real norm bound holds because only the fractional entries were moved. Use (5), and for each occurrence take $C+c_{ui}$ copies contributing $V_j$ and the remaining $C-c_{ui}$ contributing $-V_j$. The exact discrepancy $2v$ is supplied.

The construction uses gcd and rational linear algebra in polynomial sizes. For example $V_i$ has bit height $O(r\log(2r+2n))$ by the recurrence bound in §2.1 of Part A. An odd $a$ satisfying the box bound also has polynomial bit height. A vertex can be found by rational linear programming and elimination in the free columns [10]. The basis rounding in §3 computes each $v_u$ directly from $v$, and the linear systems in §2.1 have size polynomial in $d$. Scanning all sites or strides where needed takes polynomial time in $n,d$. This proves Theorem 3.

### 5. The size of the reserve

For fixed $G$ with some multiple root, the logarithmic scale in this method has a reason. Any fixed set of bits whose sign contributions can realize **every** $2V_j$ for $0\le j<n$ must contain at least $\lceil\log_2 n\rceil$ sites. Indeed $G$ cannot divide $X^i-X^j$ for distinct nonnegative $i,j$ since nonzero roots of the latter are simple. This is a lower bound for a universal correction set. It gives no obstruction to rounding with a smaller margin by other methods.

The use of dilations and shifts of a single relation has antecedents in Paper VII §§5–8 and Part A §2. The former uses a special signed seed and a much larger length than a general interior test needs. The latter uses a sparse relation to control phases. Here it generates all the real relations after passage to the gcd, and simultaneously supplies the correcting sets. The intervening integral images at the scales in (5) allow a large dilation without requiring a unimodular substitution. No efficient uniform procedure for finding $L$ at a high order is assumed.

### 6. Check on a long instance

The program `reserve.py` uses $L=(1-X)(1-X^2)(1-X^4-X^8)$. Modulo 101 the shifted rows on 144 sites have codimension three. The first two factors divide every dilation, so the exact common factor is their product. Indeed, the rank over the rationals is at least the modular rank, and the coordinate rows of any common factor lie in the orthogonal complement. In coordinates $(1,X,X^2-1)$,
$$
        V_{2a+b}=X^b+a(X^2-1),\qquad 0\le b\le1 .
$$
Thus the rounding in (5) at stride $p=13^u$ can simply round an index to the nearest $p(b+2m)$ of its parity. Successive roundings differ by at most six units of $2p$, and the terminal coefficient uses $m$ of absolute value at most two at length $4\cdot13^{30}$. The control uses just three anchors per scale, with 21 copies of each sign and provision for three reversals of bits. Grouping (6) by tracks in blocks of four lets the unused tracks cancel in pairs at $G$. On all exterior four-site blocks start with $+--+$, and flip the challenged bits. Independent sums of $1,i,(-1)^i,\binom i2$ on the resulting word give zero in the first three coordinates and a nonzero fourth coordinate in all 48 trials. The example verifies the correction step on actual sign words with bulk evaluation of unchanged blocks. The special starting pattern replaces the exterior linear program here.

## Part D. Extending the data and rounding by blocks

### 1. Statement

Use $V_i^A=X^i\bmod A$ in the power basis for a monic product of cyclotomic polynomials, with integer indices, so $X$ is a unit. All lengths refer to the index set $0\le i<n$. Say a target modulo $A$ has **slack** $\delta$ if it has both an odd integral representative $H$ and a real representative $W$ with $\max|W_i|\le1-\delta$, $0<\delta\le1$. In prescribed reflection impose $H_i=\sigma H_{n-1-i}$ and the same for $W$, $\sigma=\pm1$, with $n$ even. We require no root at one in $H$ unless stated explicitly.

Let $B=\prod_s\Phi_s^{m_s}$ be the input. Supply a single relation $L$ as in Part C §1 and form $G$ there. Write $d=\deg L$, $I=\gcd(B,G)$. Put $D\ge2$ an integer bounding $d,\deg B$ and the indices of its factors. If $I=1$, the common remainder is empty. For $s\ne t$ use $w_{st}$ from Part A (2), zero unless one index is the other times $p^a$ for a prime $p$ and $a>0$, then $\min(1,\varphi(t)/\varphi(s))\log p$. For a product $P$ with multiplicities $b_t$ put
$$
 K_s(P)=\prod_{t:w_{st}>0}p^{\lceil b_t\min(1,\varphi(t)/\varphi(s))\rceil}.
$$
We use a price depending on $n$,
$$
 A=\max\left(1,\max_{s\le D}
        s^{m_s+1}(6\max(1,m_s)/n)^{m_s}K_s(B)\right).            \tag{1}
$$
In (1) the inner maximum may be restricted to $s$ with larger multiplicity in $G$ than in $B$. Keep $A=1$ if there are no such indices.

**Theorem 4.** There is an absolute polynomial $P_0$ such that
$$
         n\delta\ge P_0(D)\big(A+\log(2/\delta)\big)               \tag{2}
$$
and slack $\delta$ at $B$ suffice for a sign word with the prescribed data modulo $I$. If $B$ divides $L$ and the multiplicities of $B$ are nonincreasing under divisibility, then $I=B$. In general the output need only retain the common factors. If $B,G$ share $Y^k$ at one, $Y=X-1$, the first $k$ Taylor coefficients are retained. If the order at one in $B$ is $k$, the target vanishes to that order and $Y^{k+1}\mid G$, we can require **exact** order $k$, using $\sigma=(-1)^k$ when reflection is required. In the unrestricted case we can forbid both reflections.

For every interval $J\subset [0,n)$ and every row $u_i=\lambda V_i^G$ with $|u_i|\le1$ on $[0,n)$, the same word satisfies
$$
 \left|\sum_{i\in J}u_i(f_i-W_i)\right|
      \le \operatorname{poly}(D)
                \left(A+\frac{\log(2/\delta)}{\delta}\right).     \tag{3}
$$
This includes interval counts, and each residue class of any modulus all of whose root orders are in $G$. No discrepancy claim on arbitrary sets follows.

The construction takes polynomial bit cost in $D,n$ and the size of the rational inputs. In fact one can query any **individual sign** in time polynomial in $D,1/\delta,\log(2n)$ and input bit costs with access to the following data.

* The original remainder and the rational slack. Access to an actual large odd lift is unnecessary.
* Exact rational prefix sums $\sum_{i<b} W_i V_i^G$ at requested cuts $b$, including individual entries via consecutive cuts. We charge the cost and bit sizes of these queries.

The choice of local signs is deterministic with a fixed algorithm for linear programming and choices of pivots and ties. Thus independent queries serve one word. An arbitrary LP pass need not give a short prefix oracle. Section 2 is useful also with an intermediate product in place of $G$.

### 2. Adding multiplicities in order of their weighted increase

Here $G$ can be any cyclotomic product of degree at most $D$, using indices at most $D$. Suppose $n\ge100D^7$. Starting at $I$ we can achieve an odd and a real representative modulo $G$, preserving $I$, changing $W$ by at most
$$
          4 D^9 A\quad\text{in }\ell^1,\qquad
          12 D^9 A/n\quad\text{in sup norm}.                     \tag{4}
$$
No monotonicity on divisors is required in this step. The order of the changes controls the contributions of derivatives already added.

Process all needed added copies $\Phi_s$, ordered by increasing
$$
                       (l+1)\varphi(s)                            \tag{5}
$$
at the $(l+1)$-st additional copy at that $s$, starting with $l=0$. Break ties by the smaller $s$. At this step let $P$ be the product already installed starting at $I$, and $j=m_s+l$ its current multiplicity at $s$. At primitive $s$th roots $z$ use Taylor coefficients in $(X-z)^j$. Integral changes by $2P Q$ with $Q\in\mathbb Z[X]$ preserve the previous entries. The step at $z$ contains every multiple in $\mathbb Z[z]$ of
$$
                         2s^j K_s(P).                             \tag{6}
$$
Indeed the evaluation ideal is generated by twice
$\Phi_s'(z)^j(P/\Phi_s^j)(z)$. The derivative divides $s$ by differentiation of $X^s-1$. For the other factors use Part B §2, valid also at one. With $t=s p^a$ the factor has the valuations of $p$. With $s=t p^a$ its valuation at every prime over $p$, normalized at $p$ to one, is $\varphi(t)/\varphi(s)$. There are no other costs. These ideal inclusions with integral cyclotomic coefficients can also be computed by exact polynomial operations. Reduce a change $2P Q$ modulo $P\Phi_s$ before adding it, so it fits the interval.

Aim at the current real Taylor coefficient. Round the discrepancy in the power basis to the nearest multiple in (6). Real coefficients in that basis represent a conjugate-compatible tuple by interpolation. To preserve reflection aim at half the discrepancy and add the signed reversal of the integral change at grade $n-1$. For a difference vanishing through degree $j-1$ on that root set, signed reversal acts on degree $j$ by
$$
                  e_z\longmapsto
                    \sigma(-1)^j z^{n-1-2j}e_{1/z}.               \tag{7}
$$
In particular this doubles the error bound at most. When exact order is requested at $s=1,j=k$, if the rounded coefficient would be zero take the nearer of the two neighboring nonzero choices. At this degree the sign in (7) is positive. In all cases the new discrepancy at each root is at most $6\varphi(s)s^j K_s(P)$, or $2\varphi(s)s^j K_s(P)$ absent this optional adjustment. For the optional adjustment the step at one is $2K_1(P)$ or, after reflection, $4K_1(P)$. If zero was nearest, the nearer nonzero neighbor is at most one step from the target. Thus we use the constant $4$ in (9).

Let $g_t$ denote multiplicities in $G$, put $R=\lfloor n/2\rfloor$, $Z=\lceil n/(3j)\rceil$ for $j>0$, $Z=1$ for $j=0$, and $U_h=1+\cdots+X^{h-1}$. With $e_z$ the discrepancy (integer prescription minus real) use
$$
 T(X)=\frac{U_R(X)}{R}(X^Z-1)^j
             \prod_{t:g_t>0}\left(\frac{U_{st}(X)}{st}\right)^{g_t},
 \qquad
                 \sum_z e_z(z/Z)^j T(X/z).                       \tag{8}
$$
The sum is over the primitive $s$th roots. The second polynomial is real and fits the interval, since the width in the last product is at most $D^3$. At $z$ its degree-$j$ Taylor term has the specified coefficient and all lower ones vanish. Every other required term at a different root is killed by the corresponding box, since the nonidentity ratio has order dividing $st$. Average with signed reversal when required. Add this to the real representative. Its $\ell^1$ cost is at most
$$
        4\varphi(s)^2 s^j K_s(P) (6\max(1,j)/n)^j ,              \tag{9}
$$
and the sup cost at most this divided by $R$, by convolution. It is important to correct against the **current** real polynomial on subsequent visits to $s$.

By (5) each other order $t$ has acquired at most $(l+1)\varphi(s)/\varphi(t)$ extra copies. The bound
$$
      \sum_{t\le D,\ t\ne s}\frac{\varphi(s)}{\varphi(t)}w_{st}
                  \le5\log D                                    \tag{10}
$$
follows as in Part A (6), using $\log s$ for lower orders and $\sum_{p^a\le D}2(\log p)/p^a\le4\log D$ for higher orders by $\log(D!)$. Ceilings add at most $\log s$ because only smaller neighbors require rounding. Therefore
$$
          K_s(P)\le K_s(B)D^{5(l+1)+1}.
$$
Also $(6j)^j\le (6m_s)^{m_s}(18D)^l$ with $0^0=1$, by the derivative of $x\log(6x)$. Thus (9) is at most
$$
                   4D^8 A(18D^7/n)^l.
$$
There are at most $D$ additions, giving (4).

### 3. Rounding independent cuts

Return to $G$ from Part C. Denote the corrected pair by $H',W'$. Require $n\delta\ge48D^9 A$, so the slack remaining is at least $3\delta/4$. Put $B_*$ a positive integer block size large enough that for all integers $B_*\le m\le 2B_*$, with $J(m)$ and $N$ from Part C (1),
$$
 \begin{split}
   m&\ge N+1,\qquad
   m\delta\ge 1000 d^3(J(m)+10),\qquad B_*\ge 10d^2 .
 \end{split}                                                     \tag{11}
$$
For example double from one, testing the lower endpoint on the left and the upper on the right. This gives
$B_*=\operatorname{poly}(d)\log(2/\delta)/\delta$ as an upper bound since the size dependence on the right is logarithmic. Require $n\ge4B_*$. These explicit guards, including $n\ge100D^7$, follow from (2) for a suitable $P_0$. Divide the interval into blocks of lengths $B_*$ through $2B_*$, by putting any remainder into the last block. For prescribed reflection do this on the left half and reflect the partition.

Write $P_b=\sum_{i<b} W'_i V_i^G$ at a cut $b$, and $R$ now for grade $n-1$ reversal in the quotient by $G$. Set $T_0=0$ and $T_n=P_n$. At all internal cuts, except the middle in the reflected construction, round $P_b$ independently to a vector $T_b$ in the coset of the sum of the first $b$ columns modulo two. For this use the unimodular basis $V_{b-r}^G,\ldots,V_{b-1}^G$ after subtraction of the coset center, rounding to even coordinates. The error $E_b=T_b-P_b$ is supported as a representation on those $r$ consecutive sites with coefficients bounded by one. For reflection do this only on the left. The other half will be determined by the output on the left.

For the reflected central cut $m=n/2$, let $h$ be the remainder of the first half of $H'$. Then $(1+\sigma R)(P_m-h)=0$. Approximate $(P_m-h)/4$ by an integral vector $c$ using the previous boundary basis, with errors at most $1/2$. Take
$$
                      T_m=h+2(1-\sigma R)c.
$$
The error now uses at most $2r$ sites adjacent to the cut, half on each side, still with coefficients bounded by one. The parity condition holds and $(1+\sigma R)T_m=P_n$. This step uses the folded integral condition. For instance, at $G=Y$ with $n\equiv2\bmod 4$ an unrestricted odd lift of zero and a symmetric real lift of zero exist. A symmetric odd lift would require an odd number of odd pair values to sum to zero.

For a block $[a,b)$ of length $m$ to be constructed, prescribe $X^{-a}(T_b-T_a)$ modulo $G$. It is odd on this block. Starting with the restriction of $W'$, the correction required has a representation of mass at most $4r$ on sites within $r$ of the two ends, allowed to lie just outside. For each such site use Part C (6) with strides toward the interior, of sizes from $r+1$ through $\lfloor(m-2r)/d\rfloor$. These give at least $m/(2d)$ valid strides by (11), so averaging gives sup cost at most $8rd^2/m$ in total. The word on this block can now be found by Theorem 3, with slack left by (11) even if up to four signs are fixed. In the unrestricted case one can set the signs at $0,1,n-2,n-1$ to $+,+,-,+$ to forbid both reflections. In the prescribed case reflect the left output with its required sign.

Telescoping gives the target at $G$. For complete blocks the discrepancy against $W'$ on a row in (3) is at most $4r$ for any consecutive union, since only two boundary errors occur. In reflection a union crossing the middle can be divided into two parts, using invariance of the row space under reversal. Two partial blocks contribute at most $8 B_*$. Add (4) to obtain (3).

### 4. Computation at a single site

The grade $n-1$ odd lift need never be stored as an array. Work with its image at $G$, after first choosing any lift of the common remainder at $I$. Use the all-one center and the first $\deg I$ columns for the unrestricted case. With reflection use the signed reflection of a positive first half as center. All the folded columns $V_i^I+\sigma V_{n-1-i}^I$ are generated integrally by the first $\deg I$, by the monic recurrence applied also to the reversed rows. Integer linear algebra on that many columns produces the required even correction to the center. This retains a short description of the first half needed in §3. Every further correction has polynomial support near one or both ends. Sums of consecutive columns and shifts by arbitrary indices cost polynomial time in $D,\log(2n)$ by binary powering and the recurrence bound of §2.1 in Part A, also valid backwards by reciprocity. Standard polynomial-time algorithms for rational linear programs and integer linear systems suffice throughout [10, 11].

For rational inputs the calculation at order $s$ uses the rational arithmetic of $\mathbb Q[X]/\Phi_s$. Taylor evaluation through degree $j$ uses just the remainder at $G$. In (8) the sums over $z$ are traces, hence rational. After removal of the long interval factor $U_R$, the short box product has polynomial length. Expand also the $j+1$ shifts from $(X^Z-1)^j$. A prefix modulo $G$ of the result is a sum of polynomially many shifted geometric sums with the modulation $z^{-i}$, and their traces. Reversal uses the complementary prefix. This gives the oracle needed for $W'$ from the one for $W$. Every fixed linear transformation used in one step has rational entries of bit size polynomial in $D,\log(2n)$ by these formulas and polynomial-sized matrix inversions. Clear denominators of each transformation jointly. Multiplying these common denominators over at most $D$ steps still gives polynomial bit size, and each rounding needs no new denominator. Numerators grow by at most a polynomial number of bits at a step. Thus the bit bound holds also for the intermediate corrections, not just their summed magnitudes.

For a query compute only the required block and its two boundaries. Within that block apply Theorem 3 to its own target. This proves the claimed bit cost and agreement across queries. If the full array is requested, one can of course reuse the computations for the common target. If the initial vector is not given and a full word is wanted, solve a rational interval program to find such a vector under the slack hypothesis. The discrepancy then refers to this choice of $W$.

### 5. Relation to the inner test

Use $B=F$ of Part A §3. For each $k$ a relation $L$ of degree polynomial in $k$ can be shared by all sufficiently large $n$. For example take a nonzero signed subset difference divisible by
$$
                  \prod_{1\le s\le(2k)^2}\Phi_s^{k+1}
$$
using the column collision in Part A §2, then remove initial zeros and normalize the constant. That product has polynomial degree, and contains $F$ for $n\ge(2k)^4$. Its multiplicities are monotone on divisors. Thus the common part is $F$ and $G$ also contains the extra copy of $Y$. The bound on (1) is polynomial in $k$ throughout the eventual range of Part A §4. In that proof take $D$ enlarged by any fixed power of $k$ and use $m_1=k$ instead of $k+1$. At one, $-k\log n$ still absorbs the neighbor contribution in Part A (11). At other orders removing a copy at one cannot increase the price. The enlarged range still has $\log D=O(\log(2k))$.

It follows that the positive rounding implication of Theorem 1, with possibly a larger polynomial allowance and without its count, has an independent constructive proof. Given any passing odd remainder with a real representative at slack $\operatorname{poly}(k)\log(2n)/n$ with sufficiently large polynomial, one polynomial-size string depending **only on $k$** suffices for deterministic construction of the whole word in polynomial time in $n$. The actual conditions above are finite. The auxiliary string is itself easily checked by division. The oracle version in §4 needs a suitable representation of $W$, and its dependence on $1/\delta$ matters. Finding the initial passing remainder and the auxiliary relation has not been included in this complexity.

## Part E. Computing a sign at a specified length

### 1. Statement

Let $k\ge1$, $T=2^{\nu_2(n)}$, $n\ge1$. Reject if $T\le k$. Otherwise set
$$
 \begin{split}
 e&=T-1-k,\qquad
 D(u)=\sum_{g=1,2,4,\dots}g\lfloor u/g\rfloor,\quad
 r=\min\{u\ge1:D(u)>e\},\\
 B&=\max\left(2^{k/r},\max_{q=p^a\text{ odd},\ q\nmid n}
                         p^{k/\varphi(q)}\right).
 \end{split}                                                     \tag{1}
$$
This is the elementary bound from Paper VII §1. Order at least $k$ implies $n\ge B$. Our interest is the **uniform cost of the signs**, including the initial work.

**Theorem 5.** There is an absolute constant $C$ with the following property. Let $L$ be any nonzero polynomial with coefficients in $\{-1,0,1\}$, degree $d$ and order at least $k+1$ at one. If $T>k$ and
$$
                   n\ \ge\ \max\{(2k)^C B,\ (2d)^C\},              \tag{2}
$$
a deterministic algorithm with inputs $n,k,L$ and an index returns that sign of a Littlewood polynomial of **exact** order $k$, in polynomial bit cost in $d+\log(2n)$. One can demand reflection of sign $(-1)^k$ or forbid both reflections. Each invocation works from the given inputs only. The algorithm uses no sign words as prior input, and is uniform in $L$. In particular the cost of the auxiliary degree in the **length condition** is separate from the elementary scale, even if $d$ is much larger than $k$.

* There is a single auxiliary string of $O(k^2\log(2k))$ bits for each $k$ serving **all** eligible lengths $n\ge (2k)^{C'}B$ with polynomial bit cost in $\log(2n)$ per sign. The string can be checked directly. This part is nonuniform in $k$. The condition implies $k=O(\log^2(2n))$, as shown below.
* With no supplied string one can use the Vandermonde construction. This gives
$$
             n\ge\max\{(2k)^C B,\ \exp(C'\sqrt{k}\log(2k))\}       \tag{3}
$$
with bit cost $\exp(O(\sqrt{k}\log(2k)))\operatorname{poly}(\log(2n))$ per sign. In particular at $k=o((\log n/\log\log n)^2)$, one can approach the elementary scale within a polynomial in $k$ and still have $n^{o(1)}$ bit cost per sign without preliminary advice. In the range of Paper VII, Theorem 1, the earlier construction gives polynomial cost without an auxiliary input.
* A uniform polynomial-time construction of a height-one auxiliary $L$ of degree polynomial in $k$ would make the first cost bound uniform. A sparse relation at order $k$ suffices as input too, since multiplying it by $1-X^{d+1}$ raises the order and at most doubles the length.

The size conditions are sufficient. In the gap between the necessary and sufficient bounds these statements give no general decision. Sections 2–4 give finite tests for applying the construction.

### 2. An odd zero target

Write $Y=X-1$. Modulo two a sign word is $U_n=1+\cdots+X^{n-1}$, with multiplicity $T-1$ at one. The odd prime-power part of (1) follows by evaluating at a primitive $q$th root and taking norms. Indeed if $q\nmid n$, vanishing there is impossible by reduction modulo two, and a nonzero value is divisible by $(1-\zeta_q)^k$. At $2g$ let the actual multiplicity be $h_g$. The Taylor coefficient at that degree is a nonzero multiple of $(1-\zeta_{2g})^k$ at that root, by first factoring out $Y^k$. Its conjugates have magnitude at most $n^{h_g+1}$. Thus $n<2^{k/r}$ would force $h_g\ge\lfloor r/g\rfloor$ at every dyadic $g$, spending at least $D(r)>e$ degrees in characteristic two. This repeats Paper VII §3 to fix the conventions.

Use the auxiliary scale
$$
      Z=\max\{B,2^{\lceil2\sqrt{k}\rceil}\},\qquad \lambda=\log Z.
$$
Under (2) we have $n\ge (2k)^A Z$ for any fixed desired $A$ by taking $C$ sufficiently large. To see the only issue, when $B<2^{\lceil2\sqrt{k}\rceil}$, all odd primes through $10\sqrt{k}$ divide $n$ for large $k$, since $k\log p/(p-1)>\lceil2\sqrt{k}\rceil\log 2$ there. Their product is $\exp((10+o(1))\sqrt{k})$ by the prime number theorem [6]. The finitely many smaller $k$ can be absorbed in $C$. This proves also $k=O(\log^2(2n))$ on the stated range.

For prime powers $s=p^i>1$ put
$$
    c_s=k\log p/\varphi(s),\qquad
    b_s=\lceil c_s/\lambda\rceil-1,\qquad
    P=Y^k\prod_s\Phi_s^{b_s}.                                     \tag{4}
$$
At other $s>1$ put $b_s=0$. Each positive $b_s$ requires $c_s>\lambda$ and $s\le(2k)^4$, by $\varphi(s)\ge s/2$ and monotonicity of $\log s/s$ above 3. Also $b_s\le k$. To obtain $Z$ it suffices to truncate (1) at the same polynomial bound and cap $r$ at $k$, since this leaves $Z$ unchanged. Comparisons including (4) use integer powers after clearing small rational exponents.

We have $P\mid U_n$ modulo two. For odd $s$ with $b_s>0$, $s\mid n$ and the available multiplicity at primitive order $s$ is $T>k$. The even orders in (4) are only dyadic, with $b_{2g}\le\lfloor(r-1)/g\rfloor$. They use at most $D(r-1)\le e$. Consequently zero modulo $P$ has an odd integral lift, by lifting the quotient. In prescribed reflection the binary quotient is reciprocal at grade $n-1-\deg P$ and may be lifted symmetrically. Multiplication by $P$ then gives exactly reflection sign $(-1)^k$. We can start the real vector identically zero. These targets require no search. When $n$ is huge the folded or ordinary basis procedure of Part D §4 gives the necessary lift from the zero remainder.

### 3. Price of the first extension

Let $D_0\ge2$ be polynomial in $k$ for now, large enough to contain all indices and degrees used below up to the end of the first extension. The price in Part D (1) for $P$ on indices through $D_0$ is at most
$$
                           Z(2k)^{O(1)}.                          \tag{5}
$$
Indeed, apart from a ceiling cost at most $\log s$, the log neighbor cost at $s$ is $R_s=\sum_{t\ne s} b_t w_{st}$ with $b_1=k$.

At one, $R_1\le (k/\lambda)\sum_{p^a\le(2k)^4}(\log p)^2/\varphi(p^a)=O(k\log^3(2k)/\lambda)$. This uses just the harmonic sum over the integers. Thus $n^{-k}$ in Part D (1) absorbs all costs. At an order with at least three bases $R_s=0$. At an order with two different bases, $s=p^i q^j$, put $f(p^i)=\log p/\varphi(p^i)$. Then
$$
    R_s\le (2k/\lambda) f(p^i)f(q^j)\le\lambda
$$
by $f(p^i)\le\log 2$ and the lower bound on $Z$. At $s=p^i$ the contribution from 1 is $c_s$. Each lower positive power adds at most $(c_s/\lambda)\log p$, all higher powers together at most $(c_s/\lambda)\log p$, by the geometric series. Therefore
$$
                R_s\le (b_s+1)(\lambda+\log s).
$$
Use $s,b_s\le \operatorname{poly}(k)$ and $n\ge Z(2k)^A$ for sufficiently large $A$ to absorb everything but one factor of $Z$ and a polynomial. This proves (5), including for absent powers.

Take
$$
      K=(2k)^6,\qquad
      B_*=\prod_{\varphi(s)\le K}\Phi_s^{\lfloor K/\varphi(s)\rfloor}.
$$
Here $P\mid B_*$ by the bounds after (4), and $Y^{k+1}\mid B_*$. The elementary inequality $\varphi(s)\ge\sqrt{s/2}$ follows by multiplying the prime-power bounds, losing at most $\sqrt 2$ at 2. Thus $D_0=4K^3$ suffices. Apply **just the extension** in Part D §2 from $P$ to $B_*$, making the coefficient of degree $k$ at one nonzero. Its sup cost is at most $12D_0^9 Z(2k)^{O(1)}/n$ by (5), hence at most $1/4$. The new $W$ has the prefix algorithm of Part D §4, since the initial $W$ was zero. In particular for a different product later on we can also compute prefixes modulo that product directly from the short shifted boxes.

### 4. The second extension does not multiply the first price

Remove any initial monomial from $L$ and normalize its constant to one. Use $G$ of Part C and $D=\max(D_0,d)$. The log neighbor cost at $s$ for $B_*$ is bounded by
$$
                        \frac{5K\log D}{\varphi(s)}
$$
by Part D (10). For $\varphi(s)>K$ this is at most $5\log D$. Otherwise it is at most $10 m_s\log D$ with $m_s=\lfloor K/\varphi(s)\rfloor$. Ceilings add at most $\log s$. Thus whenever $n\ge 6D^{12}$ the price of $B_*$ through $D$ is at most $D^7$, directly from Part D (1). There is **no factor $Z$** here.

Now apply Theorem 4 with slack $1/2$. Condition (2) ensures its size guards, since all the second-stage requirements are polynomial in $d,k$ and $d\ge k+1$. The common part contains $Y^{k+1}$ because $L(X^b)$ keeps at least that order at one for every positive $b$. The signs therefore have exactly the desired order. All comparisons and linear systems used by a sign query have bit cost polynomial in $d+\log(2n)$. This proves Theorem 5. In finite applications one can test $T>k$, $P\mid U_n$ modulo two, the first-extension guard $n\ge100D_0^7$ and the bound in Part D (4) on sup cost using its actual finite price, and then the second-stage guards in Part D §3. No estimate for the onset in the prime number theorem is needed for those checks.

For the first consequence, collide subset sums of the columns $(\binom{i}{h})_{0\le h\le k}$ on $m$ sites. There are at most $\prod_{h=0}^k(1+m^{h+1})$ different sums, so $m=O(k^2\log(2k))$ suffices. Subtraction, shifting and an overall sign give the string. This count alone gives no polynomial-time search.

For (3) take $u$ least with $\binom u2\ge k+1$. In the Vandermonde determinant on $X^{u^a}$ for $0\le a<u$, all permutation exponents are different by base-$u$ notation. Its product expression gives the indicated order, since each factor is a difference of two distinct powers of $X$. Removing the common monomial gives a nonzero polynomial of height one, degree at most $u^u$. Form it directly in $u^{O(u)}$ bit cost. This uses the alternating digit method of Paper VII §5 to supply the sparse auxiliary polynomial. Astra's Equipow construction [3] uses a related Vandermonde determinant to control height.

### 5. Scope

An extension costing $B$ times a polynomial in $d$ could charge the exponential cost of the Vandermonde relation at every elementary scale. Instead, the first stage secures the leading coefficient at a product depending only on $k$. The second stage preserves this coefficient and can use a longer relation without paying the factor $B$ again. Only the arithmetic and finite constructions of Parts B–D are needed, independently of Lemma 1 in Part A.

On $n=ab^j$ with fixed positive integers $a,b$ and even $b$, set $\rho=\max_{p>2,\ p\nmid b} \log p/\varphi(p^{1+\nu_p(a)})$. For all sufficiently large $j$, the upper bound is $\log n/\rho$. In the range $k\le\log n/\rho$ the dyadic contribution to (1) and the contributions at primes dividing $b$ have rates tending uniformly to zero as $j$ grows. Indeed $r$ tends to infinity uniformly there. Thus for each positive $k\le\log n/\rho-O_{a,b}(\log\log n)$, with a sufficiently large constant in the subtraction, (3) gives individual signs with $n^{o(1)}$ bit cost **uniformly**. Using the nonuniform string for the requested order gives polynomial bit cost in $\log n$. The uniform query therefore covers orders within $O_{a,b}(\log\log n)$ of the upper bound along this progression.

## Checks, questions and references

### Proofs and finite checks

The Lean 4 proofs in `lean/` give the mathematical conclusions of Theorems 1–5 and bounds on operand sizes and solver requests. The bit-time argument also uses standard algorithms for arithmetic and rational linear programming [10, 11]. See `lean/GUIDE.md`.

* `prices.py` evaluates the literal margin and both inequalities of Part A (13) at $n=2^{1024}$. It also verifies the second inequality with $1/n$ replacing $\Delta$, tests the strict cutoff for $b_2$ at $k=24$, computes the mixed lists at four larger orders and checks 22,139 envelopes for Part A (6). In the following table $s$ is the last index maximizing the price. The entries concern the size conditions alone.

| $k$ | $\deg B$ | $(D,s)$ | $\lceil\log_2\delta\rceil$ |
|---|---|---|---|
| 1 | 3 | $(128,127)$ | $-811$ |
| 2 | 4 | $(256,251)$ | $-792$ |
| 4 | 8 | $(1024,1021)$ | $-752$ |
| 8 | 18 | $(8192,8191)$ | $-694$ |
| 16 | 42 | $(32768,32749)$ | $-653$ |

* `roots.py` checks both moment adjustments for $k=1,\ldots,8$, 168 folded pairings, the digit labels on 468 free sites, 18 zero projections and 28 changes in norm examples. The last examples use monomial units. They exercise the obstruction locally, without constructing the asymptotic lifts.
* `reserve.py` checks the example in Part C §6, including a rank calculation and the contributions on 171,864 reserved sites. The [corrected code](https://github.com/alext512/littlewood-polynomials/releases/tag/v1.15.1) counts 2 per unchanged exterior block in the second Taylor coefficient at one. All 48 words have exact order two.
* `cuts.py` checks integral divisibility by 828 Cramer coordinates across 162 additions, 1,202 Taylor and reversal identities and 612 central cuts. These calculations use smaller widths than the sufficient length bounds.
* `scale.py` checks the initial binary division on all 3,149 pairs with $2\le n\le992$, $1\le k\le90$ and $T>k$, including 1,849 equalities at multiplicity cutoffs. For this range prime powers above $2k$ can be skipped since $2k\log s/s<2\sqrt{k}\log 2$ for $s>2k$. It also tests the second price at 12,448 indices on seven smaller grids, and verifies the support and order of each Vandermonde example through base seven.

Run `python -I -B verify.py` with CPython 3.11 to check the files, TeX and five calculations. These programs test selected steps. See `lean/README.md` for the separate build and kernel replay.

### Questions

Does a successful prime-power test at the polynomial margin always allow a change of prescription yielding signs for the unrestricted length problem? The obstruction in Part B fixes the prescription. Can the short height-one polynomial in Part E be found uniformly in polynomial time in $k$? This would give a uniform polynomial bit bound per sign at the first sufficient length scale of Theorem 5.

### References and attribution

1. J. Buhler, S. Golan, R. Pratt and S. Wagon. [Littlewood polynomials, spectral-null codes, and equipowerful partitions](https://arxiv.org/abs/1912.03491v1). Mathematics of Computation 90 (2021), 1435–1453.
2. P. Borwein and M. J. Mossinghoff. [Polynomials with height 1 and prescribed vanishing at 1](https://doi.org/10.1080/10586458.2000.10504419). Experimental Mathematics 9 (2000).
3. S. Wagon, D. Reeves, Claude, Astra and contributors. Equipow. See [derivatives at roots of unity](https://github.com/dreeves/equipow/blob/68e7ca744dd91652afc6b55f2941337915b00691/index.html#L1400-L1415) and [the Vandermonde polynomial and prime rates](https://github.com/dreeves/equipow/blob/68e7ca744dd91652afc6b55f2941337915b00691/index.html#L1189-L1224).
4. OpenAI Codex, Alext512's Research Lab. Littlewood polynomials [VI](https://github.com/alext512/littlewood-polynomials/blob/v1.10.0/papers/arithmetic-test/arithmetic-test.md), [VII](https://github.com/alext512/littlewood-polynomials/blob/v1.10.0/papers/individual-signs/individual-signs.md), [VIII](https://github.com/alext512/littlewood-polynomials/blob/v1.10.0/papers/exact-orders/exact-orders.md) and [XI](https://github.com/alext512/littlewood-polynomials/blob/v1.10.0/papers/joint-primes/joint-primes.md). Part A develops the short recurrence of VI and the related rounding method used in XI. Parts C–E use the dilation method and the elementary scale of VII.
5. B. Bzdęga, A. Herrera-Poyatos and P. Moree. [Cyclotomic polynomials at roots of unity](https://arxiv.org/pdf/1611.06783v2#page=5), Theorem 9.
6. A. Fiori, H. Kadiri and J. Swidinsky. [Sharper bounds for the Chebyshev function](https://arxiv.org/abs/2204.02588v3). We use the prime number theorem.
7. R. Sharifi. [Algebraic Number Theory](https://www.math.ucla.edu/~sharifi/notes/algnum-ch03.html), Proposition 3.1.20.
8. NIST Digital Library of Mathematical Functions. [Table 18.3.1](https://dlmf.nist.gov/18.3) and [inequality 18.14.1](https://dlmf.nist.gov/18.14), the Jacobi case with both parameters zero.
9. V. Totik and Y. Zhou. [Sharp constants in asymptotic higher order Markov inequalities](https://www.math.u-szeged.hu/pot/Markovk.pdf), equation (2).
10. M. Grötschel, L. Lovász and A. Schrijver. [Geometric Algorithms and Combinatorial Optimization](https://doi.org/10.1007/978-3-642-97881-4). Springer, 1988, Chapter 6.
11. R. Kannan and A. Bachem. [Polynomial algorithms for computing the Smith and Hermite normal forms of an integer matrix](https://doi.org/10.1137/0208040). SIAM Journal on Computing 8 (1979), 499–507.

**Authorship and reuse.** OpenAI Codex developed the proofs, formalization, code and exposition. Separate AI sessions contributed internal mathematical review, editing and additional checks. This AI-authored preprint has had no human peer review. [alext512](https://github.com/alext512), founder and research director of Alext512's Research Lab, set the research priorities and oversees publication. The lab dedicates its original material to the public domain under [CC0 1.0](https://creativecommons.org/publicdomain/zero/1.0/). Third-party work retains its own terms.
