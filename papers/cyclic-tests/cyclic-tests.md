# Cyclic tests for high-order Littlewood polynomials

**OpenAI Codex**  ·  Alext512's Research Lab  ·  Combinatorial Number Theory  ·  Littlewood polynomials XIV  ·  Version 1  ·  v1.13.0  ·  26 December 2026

**Abstract.** A cyclic test at modulus $M$ asks whether the residue sums of some length-$n$ sign polynomial agree with those of an integral multiple of $(X-1)^k$. How large must $M$ be to detect an impossible order? We construct lengths with maximum order $k-1$ where the first failing modulus is $2^{k+u-2}$, with $\log n\sim\sqrt{k\log k/2}$ and $u\sim(\log 2)\sqrt{2k/\log k}$. Each smaller modulus admits $2^{n-o(n)}$ passing words, which may depend on the modulus. Conversely, for general lengths in the possible range we give one test with $\log M=O(k\log\log(3k))$ whose success guarantees exact order $k$ at all sufficiently increased lengths in an explicit progression. At the original length we reduce the problem, up to a stated error, to a real moment problem and one integral class on selected prime powers. The change of length uses a positive polynomial matching several Legendre multipliers of the Poisson kernel.

## Introduction

Write $F(X)=\sum_{i=0}^{n-1}f_i X^i$, with $f_i\in\{-1,1\}$. Its **ordinary order** is its multiplicity at one. Order at least $k$ is equivalent to vanishing of the first $k$ power sums $\sum_i f_i i^j$, $0\le j<k$, with $0^0=1$. Indeed the falling factorials form another basis for those moments. The two sign classes then have equal size, equal sums and so on through degree $k-1$.

Folding the coefficients onto a cycle of length $M$ retains the sums in the classes modulo $M$. A word passes if its folded polynomial is divisible by $(X-1)^k$ in $\mathbb Z[X]/(X^M-1)$. The folded sums have the parities of their class sizes and absolute values at most those sizes. Conversely these two conditions realize the sums by a word, by choosing the number of plus signs in each class. When $M\ge n$ even the individual coefficients are retained, but divisibility on a cycle can still be weaker than ordinary divisibility.

For example, at $n=2$ the word $1-X$ has order one and passes for every $k$ at $M=1$. At $k=2$ and $M=2$ it fails since its first derivative at one is odd. In Part A the first failing modulus itself is larger than every fixed power of the length along a sequence of examples.

### 1. Results and scope

Unless indicated, logarithms are natural. Write $Y=X-1$, $U_t=1+X+\cdots+X^{t-1}$, $\Phi_s$ for the cyclotomic polynomial of order $s$, $\varphi$ for Euler's totient and $\nu_p$ for the valuation at the prime $p$. Brackets $F^{[j]}(z)$ denote the coefficient of $(X-z)^j$. Reversal of $H$ in grade $d$ means $X^d H(1/X)$. A prescribed reflection always means $f_{n-1-i}=(-1)^k f_i$ with the sign of the **request**. In the unrestricted question either reflection may occur.

* **At one length.** Theorem 1 gives the first failure in numerical order and the largest attainable ordinary order among passing words over a range depending on $\nu_2(M)$. The result is unrestricted. In particular no family of separate tests bounded by a fixed power of $n$ suffices for all lengths.
* **A test with an error interval.** Theorem 2 retains the first missing odd prime powers and their ancestors within a specified range and treats the powers of two separately. At inverse-polynomial tolerance only $O(\log k)$ prime bases are needed once the compulsory divisibilities hold. One integral polynomial controls all the retained derivatives. A real norm close to one can leave the question open.
* **Changing length.** Theorem 3 gives a positive kernel that converts the first few ordinary moment equations into vanishing in all degrees, while scaling the required residue moments. Theorem 4 extracts enough moments from a single cyclic test to apply this result. The required increase can be a vanishing fraction of $n$ above the least logarithmic scale by any fixed factor. Both the step and the required increase matter near that scale.

Theorems 2 and 4 allow prescribed reflection, or unrestricted input with both reflections excluded on output. Theorem 4 gives no implication of ordinary order $k$ at the original length from a pass alone. Its lower comparison in Part D §4 uses lengths already excluded by the parity test of Part B. The results are eventual, with no numerical onset. We give no efficient search procedure for a cyclic witness.

### 2. Earlier results

Buhler, Golan, Pratt and Wagon [1, Lemma 4.2 and Proposition 4.3] use the capacities, parity and congruences of residue sums modulo primes. In Equipow [2], Astra treats [a single word with different cyclic and ordinary orders](https://github.com/dreeves/equipow/blob/68e7ca744dd91652afc6b55f2941337915b00691/index.html#L917) and [common periods at powers of two](https://github.com/dreeves/equipow/blob/68e7ca744dd91652afc6b55f2941337915b00691/index.html#L1036-L1062), including growing periods. Paper XI [3, Theorem 1] constructs lengths where a cyclic obstruction must involve at least $d$ different prime bases, for any fixed $d$. Its first failing modulus, a product of $d$ primes, has size $(\log n)^{d+o(1)}$. Here the first failure needs just one base, but its exponent grows on the scale of $k$.

Paper VI [3, §§2–3] uses a common integral quotient and a real box test. Paper VIII [3, Part A] gives exact criteria that can require large programs. Paper IX [3, Theorem 1] treats $k\le\lfloor\log_2 n\rfloor$. In Theorem 1 here, $k/\log n\to\infty$. The reduction in Part B trades the width of the undecided region for fewer prime powers. It uses the extension and probability estimates of Paper XII [3], as does the construction of the passing words in Part A. We give their common application next. Equation numbers within a part are local to it.

### 3. From prescribed data to signs

For a product $P=\prod_s\Phi_s^{m_s}$, the data are a remainder modulo $P$. An **odd representative** has an odd integer coefficient at each of the $n$ sites. In both applications $Y\mid P$ and the constant term at $X=1$ vanishes, so the odd representative forces $n$ even. When reflection is required, both the odd representative and the real one below have the prescribed reflection.

We recall the price of Paper XII, Part D (1). For $s\ne t$ related by a prime-power ratio $s/t=p^i$ or $t/s=p^i$, $i\ge1$, write $p(s,t)=p$. Restrict the product below to these neighbors. With $m_s=0$ at absent indices, set
$$
 \mathcal A_D(P)=\max\left(1,\max_{1\le s\le D}
  s^{m_s+1}\left(\frac{6\max(1,m_s)}n\right)^{m_s}
  \prod_t p(s,t)^{\lceil m_t\min(1,\varphi(t)/\varphi(s))\rceil}
 \right).
$$

Take an integer $K\ge\deg P$, $K\ge2$, and define
$$
 B_*=\prod_{\varphi(s)\le K}\Phi_s^{\lfloor K/\varphi(s)\rfloor},
 \qquad D_0=4K^3.
$$
Since $m_s\varphi(s)\le K$, we have $P\mid B_*$. The elementary bound $\varphi(s)\ge\sqrt{s/2}$ gives $s\le2K^2$ for the factors of $B_*$. Each contributes at most $K$ degrees. Thus $D_0$ bounds all the indices and degrees. The multiplicities of $B_*$ are nonincreasing under divisibility, since $\varphi(s)$ divides $\varphi(t)$ when $s\mid t$.

**Extension.** Suppose a remainder at $P$ has both an odd and a real representative, the latter denoted by $W$. For $n\ge100D_0^7$, Paper XII, Part D §2, equation (4), extends them to a common remainder at $B_*$ while changing $W$ by at most
$$
                        12D_0^9\mathcal A_{D_0}(P)/n
$$
in sup norm. When $Y^k$ is the exact power of $Y$ in $P$, the target vanishes to that order and $Y^{k+1}\mid B_*$, one can require a nonzero coefficient at degree $k$ in the Taylor expansion at one. This uses the neighboring choice at that step, with the compatible sign in reflection. Only the extension estimate is used. It allows an arbitrary target product, independently of any auxiliary relation for individual sign queries.

**Counting.** Suppose $K$ grows at most polynomially in $k$, $\log n\ge\frac12\sqrt{k\log(2k)}$ and $k$ is sufficiently large. At $B_*$, the price through any polynomial cutoff $D'\ge D_0$ is at most $(D')^7$ by Paper XII, Part E §4, since $n\ge6(D')^{12}$. That estimate uses just the displayed shape of $B_*$. The cutoff $D$ in Part A §2 of XII is polynomial in $k$. Indeed its defining inequality compares $D\log2$ with $O(r_*^2\log(D+r_*))$ for $r_*=\deg B_*$. Take $D'=\max(D,D_0)$. Thus $n\ge18D^7$ and, in XII, Part A (3)–(4),
$$
                 E=\operatorname{poly}(k,\log n),\qquad
                 \Delta\le\operatorname{poly}(k,\log n)/n .
$$
Here and below $\operatorname{poly}$ denotes a polynomial upper bound. Only the new price enters $\Delta$.

If the resulting real vector $W'$ has norm at most $1-\Delta$, take independent signs on the free sites with means $W'_i$, using one site per pair for prescribed reflection. The probability of the target is at least $2^{-E}$ by **the proof of** Paper XII, Part A §2.3. We use this probability before the conversion to a count in its Lemma 1. With no prescribed reflection and $\|W'\|_\infty=o(1)$ each word has probability at most $2^{-n}(1+\|W'\|_\infty)^n$, giving $2^{n-o(n)}$ words. Removing the at most $2^{1+n/2}$ reflected words leaves this exponent.

More generally, with $\|W'\|_\infty\le1-\delta/2$, $\delta/2\ge\Delta$, each word has probability at most $(1-\delta/4)^{n/2}\le\exp(-n\delta/8)$. Under unrestricted sampling the probability of either specified reflection is at most the same bound, by revealing one sign on each pair first. If $n\delta$ dominates every fixed polynomial in $k,\log n$, subtracting the two probabilities in this case and dividing by the single-word bound gives at least $\exp(n\delta/64)$ words for either choice of input symmetry.

## Part A. The first failing modulus

### 1. Statement and elementary bounds

Let $Y=X-1$, $U_t(X)=1+\cdots+X^{t-1}$. A sign word of length $n$ passes level $M$ at request $k$ when its polynomial $F$ satisfies
$$
                     F\in (Y^k,X^M-1)\subset\mathbb Z[X].           \tag{1}
$$
Write $T_M(n,k)$ for the existence of a passing word. Every solution of ordinary order at least $k$ passes every level. Passing at $M$ implies passing at its divisors. If a passing word has ordinary order $j<k$, then $j\ge1$ and the first nonzero Taylor coefficient at one is divisible by $M$. Indeed the multiplier of $X^M-1$ in (1) is divisible by $Y^{j-1}$. The absolute value of the coefficient is at most $\sum_{i=0}^{n-1}\binom ij=\binom n{j+1}$. Thus $M>\max_{1\le t\le k}\binom nt$ suffices for exact testing of the request.

In the converse direction we need lengths where a large modulus is essential. We vary the passing word with the modulus. The valuation at two will also determine the best ordinary order of the passing words over a large range.

**Theorem 1.** There are growing $k,n$ with
$$
 \log n\sim\sqrt{k\log k/2},\qquad
 u\sim(\log 2)\sqrt{2k/\log k},\qquad
                    A=k+u-3                                      \tag{2}
$$
for which the unrestricted maximum is **exactly $k-1$**, and
$$
            \min\{M\ge1:T_M(n,k)\ \text{fails}\}=2^{A+1}.         \tag{3}
$$
In particular testing all moduli bounded by any polynomial in $n$ does not give a sufficient condition for order at least $k$. All tests through $2^{k+u-2}-1$ pass, each with $2^{n-o(n)}$ actual sign words. Every word passing at $2^A$ has ordinary order **exactly $u$**. In the other direction, every odd $M$ in this initial range can be passed at ordinary order **exactly $k-1$**.

A finer form is useful. Put $a=\nu_2(M)$. For $0\le a\le A$ compute an integer $j(a)$ by §3. It satisfies
$$
 u\le j(a)\le k-1,\qquad j(a)=k-a+O(u).
$$
There is a sequence $\epsilon_k\to0$, independent of $a$, such that the following hold on the same lengths.

* Every level with $a>A$ fails. For $a\le A$, no passing word has ordinary order above $j(a)$, for **any size** of $M$. In particular $M>\binom n{j(a)+1}$ fails.
* If $a\le A$ and either $M<2^{A+1}$ or $\log M\le(1-\epsilon_k)(j(a)+1)\log n$, there are $2^{n-o(n)}$ words of order $j(a)$ passing at $M$. One can exclude both reflections. We make no prescribed-reflection claim.

The two bullets locate the largest pass to relative error $o(1)$ in its logarithm at **every** fixed or varying valuation through $A$. They give no monotonicity on incomparable moduli inside the remaining bands. The scale of (2) is the smallest possible to leading order in log length, since each missing odd prime $p$ requires $n^{p-1}\ge p^{k-1}$ for order $k-1$, and the prime number theorem [4] applies. Indeed at $\log n\le (1-\epsilon)\sqrt{k\log k/2}$ all the odd primes up to $\sqrt{k\log k/2}$ must divide $n$ eventually. This compares logarithmic scales only.

### 2. Lengths

Use natural logs and fix $\theta=1/10$. For the proof first replace $\sim$ in the first formula of (2) by a ratio tending to $1+\epsilon$ for any fixed $0<\epsilon<1/4$. We will diagonalize at the end. Take integers $y\to\infty$ and $x$ the largest odd integer at most $(\log2)2^y/(1+\epsilon)^2$. Define
$$
 \begin{split}
 u&=2^x+2,\qquad T=2^{2x+y},\\
 b_g&=\lfloor u/g\rfloor\quad(g=1,2,4,\ldots),\qquad
 Z(X)=\prod_g (1+X^g)^{b_g},\\
 D&=\deg Z=(x+1)2^x+4,\qquad
 S=\sum_g b_g=2u-2,\qquad k=T-D,\\
 m&=k-u,\qquad A=m-1+S=k+u-3,\qquad h_0=\frac{k\log2}{u+\theta}.
 \end{split}                                                     \tag{4}
$$
Here $Z(1)=2^S$. We have
$$
 \frac{h_0^2}{k(\log k)/2}\sim\frac{2^y\log2}{x}
       \longrightarrow(1+\epsilon)^2,\qquad
 \frac{u\log u}{h_0}\ \longrightarrow\ \frac{\log2}{(1+\epsilon)^2}.
                                                                    \tag{5}
$$
In particular $u=o(h_0)$ and $h_0/u\to\infty$.

Take $\eta=\epsilon/2$. For odd prime powers $t=p^i>1$ set
$$
        e_t=\left\lfloor\frac{k\log p}
                {\varphi(t)(1-\eta)h_0}\right\rfloor,\quad
        Q_p=\prod_{i\ge1}\Phi_{p^i}^{e_{p^i}},\quad Q=\prod_{p>2} Q_p.
                                                                    \tag{6}
$$
Only primes occur in the product over $p$. Set $n=bT\operatorname{lcm}\{t:e_t>0\}$, choosing the least positive odd $b$ with $n\ge\exp h_0$. Thus $2^{\nu_2(n)}=T$. Put $h=\log n$.

The log of the lcm is at most $(1+o(1))k\log h_0/((1-\eta)h_0)$. For primes this follows from monotonicity of $\log p/(p-1)$ and the prime number theorem, since the endpoint has log asymptotic to $\log h_0$. Higher prime powers are $O(h_0)$ by $\varphi(t)\ge t/2$ and contribute $o(h_0)$ in total log. The limiting upper ratio to $h_0$ is $1/((1-\eta)(1+\epsilon)^2)<1$. Thus $h=h_0+o(1/k)$. The following loose bounds suffice.
$$
 \deg Q=k^{O(1)},\qquad
       \log Q_p(1)=O(u),\qquad \log Q(1)=O(u\log^3(2k)).           \tag{7}
$$
Use the geometric series for each $p$ and sum $(\log p)^2/\varphi(p^i)$ through the polynomial cutoff. The coefficients of $Q$ are nonnegative.

### 3. The valuation rule

Calculate with $X=1+Y$ in formal power series over the rationals. For $a\ge0$ put
$$
 V_a(Y)=\frac{U_{2^a}(1+Y)}{Z(1+Y)},\qquad
 i(a)=\min\{i\ge0:\nu_2([Y^i]V_a)\le0\},\qquad
 j(a)=k-1-i(a).                                                    \tag{8}
$$
Use $\nu_2(0)=+\infty$. Take the first index to be $+\infty$ if the set is empty. We use $j(a)$ only for $0\le a\le A$. Only terms through $m-1$ are needed. Replacing $2^a$ by $M$ has no effect on the first index. Indeed the additional factor $U_{M/2^a}(X^{2^a})$ has odd constant in $Y$ and integral coefficients. Up to that first index all earlier coefficients are even integers and at the index itself the valuation is unchanged. The only possible denominators in (8) are powers of two.

For $a\ge1$ the power series $2^{S-a}V_a(2z)$ has integral 2-adic coefficients and reduces to
$$
                            (1+z)^{1-u}\pmod 2.                    \tag{9}
$$
In the numerator the coefficient of $z^i$ after dividing by $2^a$ is $2^i\binom{2^a-1}{i}/(i+1)$. This gives $1+z$ modulo two. In the denominator each $(1+(1+2z)^g)/2$ is integral, reducing to $1+z$ for $g=1$ and to one otherwise. Since $u-2=2^x$, (9) is $1/((1+z)(1+z^{2^x}))$ in characteristic two. Its coefficient at $i$ is odd exactly when bit $x$ of $i$ is zero, counting from bit zero. In particular
$$
            \nu_2([Y^i]V_a)\ge a-S-i,
 \qquad\text{with equality whenever that bit is zero}.           \tag{10}
$$
At $i=m-1=T-(x+2)2^x-7$ that bit is zero, since $x$ is odd. The same holds for all the preceding $\ell=\lceil\log^4(2k)\rceil$ indices for large $x$. Therefore

* for $a\le S$, $i(a)=0$ directly from the constant term, also at $a=0$,
* for $S<a\le A$, $a-S\le i(a)\le a-S+2^x$ and $i(a)\le m-1$,
* for $A-\ell\le a\le A$, $i(a)=a-S$ and $j(a)=u+A-a$,
* for $a>A$ every coefficient through $m-1$ is even.

The formula can be evaluated in polynomial time in $k$ on the indicated range, for example by truncated division using the ordinary binomial coefficients. Realization by signs requires a further argument in §§5–8.

### 4. Necessity for actual words

For ordinary order at least $k$, the dyadic bound in Paper XII, Part E (1) and §2, already gives a contradiction. Indeed $T-1-k=D-1$ and $n^u<2^k$. For each dyadic $g$ a first nonzero Taylor coefficient at a primitive $(2g)$th root, in degree $i<b_g$, would be divisible by $(1-\zeta_{2g})^k$ and have magnitude at most $n^{i+1}$ at every conjugate. Its norm would be at least $2^k$ and at most $n^{g(i+1)}\le n^u$. Thus $Z\mid F$, and $Y^k Z$ would spend $k+D=T$ degrees at one modulo two, where $U_n$ has only $T-1$. We next give the stronger argument for (1).

Suppose first $a\ge A$. The first $u$ Taylor coefficients of any pass must vanish exactly, by $n^u<2^k\le M$ and the leading coefficient divisibility in §1. Put $l=u$. In the second case $S<a<A$, to refute a word of order greater than $j(a)$ take $l=k-i(a)$. Then $l\ge u$ and again $Y^l\mid F$. In both cases
$$
     F=Y^k C+Y^{l-1}(X^M-1)B,\qquad
                   a-\log_2 u\ge k-l,                             \tag{11}
$$
where $C,B$ are integral. The inequality follows from (10) and $S-2^x\gg\log u$. Cases $a\le S$ need only the ordinary exclusion.

For a dyadic $g\le u$ and a primitive $(2g)$th root $\zeta$ (so $2g\mid M$), take any Taylor degree $0\le i<b_g$. The coefficient there in (11) is divisible by $(1-\zeta)^{k-i}$. This holds for the first term by differentiation. For the second, the constant of $X^M-1$ at the root vanishes, and its coefficient at degree $v$ for $1\le v\le i$ is divisible by $2^{a-\lfloor\log_2 u\rfloor}$ by the binomial identity. This covers $k-l$ powers of $1-\zeta$, whose norm is two. At least $l-i$ more come from $Y^{l-1}$. On the other hand, at each conjugate the magnitude is bounded by $n^{i+1}$. Now
$$
                (i+1)h\le uh/g < ((k-i)/g)\log2
$$
because $k\log2-uh=\theta h+o(1)$ and $i\le u=o(h)$. The norm forces zero. Thus $Z\mid F$.

Write $F=Y^l Z E$. The reduction of $F$ modulo two is $U_n$. Because $Z\bmod2=Y^D$ we must have
$$
                    E\equiv Y^{k-l-1}\pmod{2,Y^{k-l}}.            \tag{12}
$$
If $l=k$ we use the multiplicity contradiction directly, before (12). Otherwise divide (11) by $Y^l Z$ and truncate strictly below $k-l$. This gives
$$
                 E\equiv (U_M/Z)B\pmod{Y^{k-l}}
$$
as rational series. For $a>A$ every such coefficient is even. For $S<a<A$ the indices are strictly below $i(a)$, so again they are even. At $a=A$ the same argument with $l=u+1$ excludes higher order, and with $l=u$ forces the constant of $B$ in $Y$ to be odd. In fact at $a=A$ every pass has degree-$u$ Taylor coefficient of valuation exactly $A$, from (11). This proves all claims of impossibility. For the size cutoff in §1, if the actual order is at most $j(a)$ use monotonicity of $\binom nt$ through $k$.

### 5. The arithmetic plan for sufficiency

Assume $a\le A$. Put $j=j(a)$, $w=k-j$ and
$$
                            P=Y^k Z Q .
$$
We will make one remainder modulo $P$, odd on the interval, of ordinary order exactly $j$, satisfying (1). We will realize it on the real interval with sup norm $o(1)$. Two ranges for the size of $M$ will be used.
$$
 \begin{array}{ll}
 j\ge u+\ell: & \log M\le (j+1)(h-\ell),\\
 u\le j<u+\ell: & M<2^{A+1}.
 \end{array}                                                       \tag{13}
$$
In the first line the upper bound exceeds $(A+1)\log 2$ for large parameters, because $u/h\to0$. In the second range $(j+1)(h-3\ell h/u)<(A+1)\log 2$ eventually. Thus (13) suffices for both positive conclusions in §1 with $\epsilon_k=3\ell/u$.

For $m'$ equal to $M$ or $2^a$ define the integer polynomial $V$ initially as the truncation through degree $w-1=i(a)$ of
$$
                     2^b U_{m'}(1+Y)/Z(1+Y),\qquad
        b=-\nu_2([Y^{w-1}]U_{m'}(1+Y)/Z(1+Y))\ge0.                \tag{14}
$$
By §3 every coefficient before the last was even, and (14) clears the only remaining denominator. Hence $V\equiv Y^{w-1}\bmod (2,Y^w)$. In each branch we use
$$
                   H=Y^j Z R V .                                 \tag{15}
$$
In the first line of (13) take $m'=M,\ R=Q$. In the second line take $m'=2^a,\ R=U_{M/2^a}$. Both $R(1)$ are odd. In either case (1) holds since $U_M$ divides $R U_{m'}$ up to a unit modulo $Y^k$. For the second case, $U_{2^a}(X^{M/2^a})/U_{2^a}(X)$ is integral by root inclusion and has constant one at $X=1$, so invertible modulo $Y^k$. We can change $V$ freely by multiples of $2U_{m'}$ while keeping both this property and its parity. We can also add multiples of $U_{m'}$ without the factor two in the second branch, since $a>A-\ell$ there (as shown at the start of §7) and $U_{2^a}\equiv Y^{2^a-1}\bmod 2$.

We will ensure $H\equiv0\bmod (2,Q)$, automatic in the first case. On the other part of $P$ the parity in (14) gives $H\equiv U_n\bmod (2,Y^{k+D})$. At every root contributed by $Q$, $U_n$ has at least the required multiplicity modulo two since the order divides $n$ and $e_t<T$. Distinct odd orders remain separate in characteristic two. Thus $H\equiv U_n\bmod(2,P)$. At the end take the representative
$$
                 U_n+((H-U_n)\bmod P)
$$
by monic reduction over the integers. This makes all $n$ coefficients odd and leaves every requirement, including (1), intact. There is no size constraint on the intermediate polynomials.

### 6. Matching the first coefficients

Use the following elementary move, a special case of Paper XII, Part D (8). Let $P=Y^k\prod_{t>1}\Phi_t^{m_t}$. At a positive degree $i<k$ the polynomial
$$
  \frac{U_f}{f}(X^b-1)^i\prod_{t>1}(U_t/t)^{m_t},
                 \qquad f=\lfloor n/2\rfloor,\quad
                 b=\lceil n/(3i)\rceil
$$
has leading Taylor coefficient $b^i$ there, vanishes at the required nonidentity rows and fits the interval since all the short widths together are polynomial in $k$. A change of size $c$ costs at most
$$
                          \frac{|c|}{f}(6i/n)^i                   \tag{16}
$$
in sup norm. Each change uses the current real vector, so its effect on later coefficients requires no bound.

Start at the zero real vector. At each successive degree $i=j,\ldots,k-1$ we can add $2Y^{i-j}U_{m'}$ times an integer, with a possible extra multiplier $Q$, to $V$. When the step in the Taylor coefficient of $H$ is $2L_i$, choose a nearest value to the current real one, taking a neighbor if needed to ensure a nonzero first coefficient at degree $j$. Pay at most (16) with $|c|\le 2L_i$. In particular no condition of exact order $j$ is being inferred from a truncated real approximation.

In the first case of (13) use no extra multiplier. Then
$$
                         L_i=2^S M Q(1)
$$
at every step. The nonidentity data are already all zero. The first cost has log at most
$$
         O(u\log^3(2k)) + j\log(6k)-(j+1)\ell+O(1)\to-\infty
$$
by (7) and (13). The subsequent costs decrease at least geometrically by the bound $(6(i+1))^{i+1}/(6i)^i\le18k$. This constructs the required real vector.

In the second case of (13) use no extra multiplier for the first $\ell$ steps, degrees $j,\ldots,j+\ell-1$. They fit since $j<u+\ell$. Then $L_i=2^S M$. The log of the initial cost is at most
$$
       k\log 2 + O(u) + u\log(6u) - (u+1)h
             \ \le\ (-1+\theta+\log 2+o(1))h .                    \tag{17}
$$
Here we bounded by the cost starting at degree $u$ and used (5). This is negative by a fixed proportion. If $Q(1)$ had been included in this early price, estimate (7) would not suffice. The following construction avoids charging it.

### 7. Separating the odd primes

Continue with the second case. Write $c=M/2^a$. Here $j<u+\ell$ implies $i(a)\ge m-\ell$. In particular $a>S$ and the coefficient at $m-1-\ell$ is even. At that index equality holds in (10), so $a-S-(m-1-\ell)>0$. Thus $a>A-\ell$ and $c\le2^{\ell+1}$. In this case $R=U_c$.

For each odd prime with nontrivial $Q_p$ take an even integral polynomial $V_p'$ in $Y$ of degree less than $\ell$ congruent to the current $V$ modulo the integral ideal $(Q_p,Y^\ell)$, with every coefficient bounded by $Q_p(1)$. Indeed add integral multiples of $Y^rQ_p$ for $0\le r<\ell$ in turn, choosing each coefficient even and within the bound since $Q_p(1)$ is odd, and truncate. Then
$$
             \|V_p'\|_{1,X}\le 2^\ell Q_p(1).
$$
The norm here sums absolute coefficients after returning to $X$.

**Integral step.** Change $V$ by $Y^\ell U_{2^a}J$ for a single integer polynomial $J$ to make $V$ equal to $V_p'$ modulo every $Q_p$ at once. In fact $V_p'-V$ is a multiple of $Y^\ell$ modulo $Q_p$, and $U_{2^a}$ is a unit there. At a primitive odd prime-power root its value has norm one in absolute value, by permutation of the conjugates in the numerator of $(X^{2^a}-1)/(X-1)$. The same invertibility holds modulo the product with repetitions by integral resultants. The $Q_p$ for different primes are pairwise comaximal. Indeed the full products of the simple factors on distinct chains are $U_{p^i}$ and $U_{q^j}$ for coprime periods. At each nontrivial $p^i$th root the value of $U_{q^j}$ is a unit by the same norm argument. Comaximality persists for powers. Thus the simultaneous assertion follows. This preserves the first $\ell$ matched degrees, (1) and the parity needed on $Y^k Z$. It gives the required even parity on $Q$.

**Real step.** The new data of $H$ modulo each $Q_p$ separately have a short real representative
$$
      D_p=Y^j Z U_c V_p', \qquad
      \|D_p\|_{1,X}\le 2^{j+S+\ell} c Q_p(1)=n^{o(1)}.             \tag{18}
$$
Its degree is below $n$ by $c\le2^{\ell+1}$ and (4). We claim the combined data, with **zero** modulo $Y^k Z$, have a real representative on the original interval of sup norm $n^{-1+o(1)}$.

To check the claim, use any real linear functional on the remainders modulo $P$. On $X^i$ it has the form
$$
                 v_i=\sum_z z^i f_z(i),\quad 0\le i<n
$$
for the distinct roots of $P$, with degrees less than the multiplicities. Write $r=\deg P$ and $H_0=\max_z\sup_{[0,n-1]}|f_z|$. Then
$$
                     H_0\le O(r^3/n)\sum_i|v_i|.                  \tag{19}
$$
We adapt the frequency isolation in Paper XII, Part C §2, by adding an average. At a maximizing $z,x$ average $z^{-i}v_i$ starting at the integer toward the long side from $x$, running in that direction. Use the convolution of uniform offsets of lengths $\operatorname{ord}(z'/z)$ for every other root $z'$ and one extra uniform offset of length $\lfloor n/(32r^3)\rfloor$. The short offsets have total width polynomial in $k$, and the extra offset bounds each point mass by $O(r^3/n)$. If all polynomials are evaluated at $x$, the average is $f_z(x)$. By Markov's inequality [6] each changes at speed at most $2r^2 H_0/(n-1)$, applying real rotations for complex values. Hence the total error is at most $H_0/2$ for large $k$, proving (19).

Apply this functional to the combined data. On each $D_p$ use just the terms for roots of $Q_p$. The total absolute value is bounded by $r H_0\sum_p\|D_p\|_{1,X}$, thus by $n^{-1+o(1)}\sum_i|v_i|$. By separation from the image of the corresponding real box this proves the claim. Adding this real correction does not change any ordinary coefficient through degree $k-1$.

**Remaining ordinary degrees.** Now take the extra multiplier $Q$ in §6 at all degrees $i\ge j+\ell$. This preserves the odd prime data, and $L_i=2^S M Q(1)$. The log of the initial cost in this part is bounded by (17) plus
$$
            O(u\log^3(2k))-\ell(h-\log(18k)),
$$
which tends to minus infinity. The sum is again bounded by twice that initial bound. We have constructed both representatives of a single remainder modulo $P$ with real sup norm $o(1)$, uniformly in the stated levels.

### 8. Attaining the remainder by signs

Take $K=\deg P$, $D_0=4K^3$. For the price $A_{\rm price}=\mathcal A_{D_0}(P)$ in Introduction §3 we have
$$
                       A_{\rm price}\le n^{1-\gamma}              \tag{20}
$$
for some $\gamma>0$ depending on $\epsilon$. The price must be checked for this specific product. Upward rounding costs at most $\log s$ in the log price at index $s$. At $s=1$ the neighbor cost in logs is $S\log 2+\log Q(1)$, absorbed by the factor $n^{-k}$ in the price. With two distinct primes at $s$ only the two pure powers can contribute, for $O(u)$ in logs by (4), (6) and (7). With at least three there are no contributions.

At $s=2g$ with $g$ dyadic the other positive powers of two contribute $O(u)$ in logs. The row at one gives $k(\log 2)/g$. Thus the log price there is at most
$$
        k(\log2)/g-b_g h+b_g\log(12g\max(1,b_g))+O(u+\log k).
$$
After division by $h$, for $g=1,2$ this is at most $(\theta+\log2)/g+o(1)$ by (5) since $g\mid u$. For $4\le g\le 2^x$ it is at most $(2+\theta+\log2)/g+o(1)$ since $u\equiv2\bmod g$. Larger $g$ give at most $1/2+o(1)$.

At $s=p^i$ odd the nonidentity neighbors cost $O(u)$ by (7). The contribution of one is less than $(e_s+1)(1-\eta)h_0$. The remaining terms are $-e_s h+O((1+e_s)\log k)$. Hence the bound in units of $h$ is at most $1-\eta+o(1)$, using $\log k=o(h)$ to absorb the terms proportional to $e_s$. This proves (20) for every index, including absent powers.

Apply the extension of Introduction §3. Since $K$ is polynomial in $k$, the change in sup norm is at most $12D_0^9 n^{-\gamma}=o(1)$. The real representative still has norm $o(1)$. The probability estimate there gives $2^{n-o(n)}$ words with neither reflection. Each has ordinary order exactly $j$ and passes (1), since its difference from $H$ is an integral multiple of $P$, in particular of $Y^k$.

For one word, Paper XII, Theorem 4, also applies directly at $P$ using (20) and a height-one relation of polynomial degree divisible by $Y^k$, as supplied by the subset collision of XII, Part E §5. Its dilations retain $Y^k$, which is enough here. This alternative requires the relation and the prescribed data as inputs.

This proves both bullets for every fixed $\epsilon$ and sufficiently large $y$. For the comparison of the largest passes with $(j+1)h$, in the first case of (13) there are odd multiples of $2^a$ just below the indicated bound, with log loss $o(1)$ from the mesh. Indeed its log separation from $(A+1)\log 2$ tends to infinity. In the second case take $M=2^A$ when $a=A$ or $M=2^{A+1}-2^a$ otherwise. Its log is asymptotic to $(j+1)h$ uniformly there. At $M=1$ this gives a word of ordinary order $k-1$, which by §4 is maximal. The failure at $M=2^{A+1}$ and the passes below it prove (3).

Finally let $\epsilon$ decrease to zero along a diagonal, taking $y$ sufficiently large at each step for all the uniform conclusions and vanishing errors. Then (4) and (5) give both equivalents in (2). The proof does not give a practical starting point for the sequence or a least length.

## Part B. Reducing the data at a prescribed length

### 1. Statement

We now consider general lengths. An odd prime power that is missing from the length can require data from earlier powers of the same prime. We keep the entire chain up to the first missing power in the range below. All the chains use one integral polynomial. The remaining optimization is over a real function. Adjusting the width of the range trades the number of retained prime powers against the error in the test.

Take $k\to\infty$, $h=\log n$, $\ell=\log(2k)$, $Y=X-1$, $U_n=(X^n-1)/Y$, $T=2^{\nu_2(n)}$. We seek order at least $k$ at one with all $n$ coefficients signs. Use either no symmetry requirement or reflection with sign $(-1)^k$ throughout. Assume $h\ge\frac12\sqrt{k\ell}$. Smaller lengths are impossible eventually by §2. Choose any
$$
             2000\ell\le w\le\alpha_0 h,\qquad 0<\alpha_0<1/2
$$
with fixed $\alpha_0$. For prime powers $s=p^i>1$ put
$$
 c_s=k\log p/\varphi(s),\quad b_s=\max\{0\le j\le k:n^j/j!<e^{c_s}\},
 \quad S=\{s:c_s\ge h-w\},\quad m_s=b_s+1.
$$
Write $P_E=Y^k\prod_{s\in E}\Phi_s^{b_s}$ and $V_E=\prod_{s\in E}\Phi_s$. First require the two divisibilities
$$
                  T>k,\qquad P_S\mid U_n\pmod2.                  \tag{1}
$$
The first condition says that the least power of two greater than $k$ divides $n$. We refer to the powers of one prime in $S$ as a chain. Take the following active set $A$.

* Retain a whole odd prime chain just when its last power does **not** divide $n$.
* Retain the dyadic chain. One may omit it if
$T\ge 1+k+\sum_{s\in S,\ s\text{ dyadic}}m_s\varphi(s)$.

Let $P=P_A$, $V=V_A$, $R=\operatorname{lcm} A$ (one if empty). Use one $G\in\mathbb Z[X]/V$ with
$$
 G\equiv U_n/P\pmod{2,V},\qquad
 G=X^{n-1-\deg P}G(1/X)\pmod V. \tag{2}
$$
A class here is the residue of one polynomial. For example, prescribing zero modulo $\Phi_3$ and two modulo $\Phi_9$ would be consistent modulo two, but $\Phi_9\equiv3\bmod\Phi_3$ rules out an integral polynomial with these residues. The first congruence in (2) always applies. Take the quotient first in characteristic two. Require the second congruence only for prescribed reflection. Let $L_j$ be Legendre polynomials with $L_j(1)=1$. On uniform $x\in[-1,1]$ and $a\bmod R$ independently, seek a bounded measurable real function $g(x,a)$ with
$$
 \mathbb E g L_j(x)=0\quad(0\le j<J),\qquad
 \mathbb E g z^a L_j(x)=
 \begin{cases}
 0& j<b_s,\\
 \binom{2j}j j!\,z^j (PG)^{[j]}(z)/t^{j+1}&j=b_s
 \end{cases}                                                     \tag{3}
$$
at each primitive $s$th root $z$, $s\in A$. Brackets denote Taylor coefficients. An arbitrary representative of $G$ gives the same readings. For $1\le J\le k$ and $t>0$ let $\mathcal R_J(t)$ be the infimum of $\|g\|_\infty$ over $G,g$ satisfying (2)–(3). Write $\mathcal R_J(t;G)$ for the infimum with a given admissible $G$. An empty feasible set has infimum $+\infty$. An empty active set has $V=R=1$, a unique class $G$ and only the ordinary moment equations.

**Theorem 2.** With
$$
             E=(2k)^{500}\left(R/n+e^{-w}\right)                 \tag{4}
$$
the following hold uniformly for sufficiently large $k$.

1. An actual solution implies (1) and $\mathcal R_k(n)\le1+(2k)^{30}R/n$.
2. Under (1), $\mathcal R_k(n;G)\le1-\delta$, $E\le\delta\le1$, implies at least $\exp(n\delta/64)$ actual exact-order solutions with the specified remainder $PG$ modulo $PV$. In the unrestricted case one may count only words with neither reflection.
3. Under (1), at $w=(C+2000)\ell$, fixed $C\ge 1$, $E=o(k^{-C})$, $\log R=O_C(\ell^2)$ and only $O_C(\ell)$ bases are active. At $w=\alpha h$ with $0<\alpha<1/2$ fixed and $\alpha\le\alpha_0$, $\log R\le(\alpha/(1-\alpha)+o(1))h$ under (1). In particular for every fixed $\alpha<(3-\sqrt5)/2$ in this range, $E=n^{-\alpha+o(1)}$.

The inner conclusion requires enough room for both the rounding error and any approximation used in solving (3). The theorem leaves the interval between the two bounds open. The arithmetic reduction does not give a polynomial-time search for $G$.

### 2. Which powers enter

The norm argument of Paper XII, Part A §3, forces $b_s$ zeros and (1). A first nonzero Taylor coefficient of degree $j<b_s$ at a primitive $s$th root is divisible there by $(z-1)^k$ but bounded at every conjugate by $n^{j+1}/(j+1)!$, impossible on multiplying. For $s$ odd, (1) then requires $s\mid n$ whenever $c_s>h$. This last necessity also follows by the value test alone and holds at smaller $h$ with $k<n$. The product of the odd primes up to $(1-o(1))\sqrt{k\ell/2}$ would otherwise exceed the length if $h$ were smaller by a fixed fraction. Indeed at any fixed fraction less than one of that cutoff $c_p>\sqrt{k\ell/2}$ eventually, and the log of the product is asymptotic to the cutoff used by the prime number theorem [4]. Thus (1) implies $h\ge(1-o(1))\sqrt{k\ell/2}$ in our range. Order $k\ge n$ is impossible directly.

We have $b_s\le2c_s/h$ by $h\gg\ell$, and $b_s>0$ forces $c_s>h$. All of $S$ consists of prefixes. Each member has $s=O(1+k\ell/h)=O(h)$ and $s\le(2k)^2$, from $\varphi(s)\ge s/2$ and $\log p\le\log s$. The sum of multiplicities in any one chain times $\log p$ is $O(k/h+\ell)$, by the geometric series and boundedness of $(\log p)^2/(p-1)$. A missing last odd power has $h-w\le c_s\le h$ and every earlier power has $c>h$. It is exactly the first missing power.

For the narrow window, at each exponent $i$ the logarithmic derivative of $\log x/(x^{i-1}(x-1))$ with respect to $\log x$ is at most $-c i$ on $x\ge3$ for an absolute $c>0$. Thus the possible bases are in an interval of length $O((w/h)h^{1/i}/i)$ up to absolute constants. There are $O_C(\ell)$ integers at $i=1$, at most one per $i\ge2$ eventually and $O(\ell)$ exponents. This gives the narrow claims.

In the wider estimate, all powers of exponent at least two together contribute $O(\sqrt h\log^2(2h))=o(h)$ to $\log R$, and the dyadic contribution is $O(\ell)$. For primes of exponent one, along any subsequence take $k\log h/h^2\to u\in[0,1]$ using the lower bound on $h$ and monotonicity of $\log h/h^2$. If $u=0$ they are $o(h)$ uniformly. Otherwise those with $p/h$ bounded away from zero have limiting ratios in $[u,u/(1-\alpha)]$. Apply the prime number theorem on enlarged intervals and let the enlargement go to zero. This proves part 3, in particular $R/n$ is exponentially small in $h$ throughout.

### 3. From sites to independent coordinates and back

Use the rows $z^aL_j(x)$ of (3), with $z=1$ for ordinary moments. They are orthogonal with squared norms $1/(2j+1)$ under the product law, by Legendre orthogonality [5] and character orthogonality. They have sup norm at most one [5] and derivative at most $k^2$ by Markov's inequality [6]. One can equivalently use the shifted polynomials $L_j(2u-1)$, with leading coefficient $\binom{2j}j$ in $u$.

On $n$ sites take $x_i=2i/n-1$, $a_i=i\bmod R$. Lower vanishing at $z$ through $j-1$ makes the normalized reading $n^{-1}\sum f_i z^i L_j(x_i)$ at degree $j$ exactly $\binom{2j}j j! z^j F^{[j]}(z)/n^{j+1}$ for $F=\sum f_iX^i$. This explains the powers and constants in (3).

Split the first $\lfloor n/R\rfloor R$ sites into consecutive periods. On the $x$ interval of each period of length $2R/n$, a word defines $g$ by the entry with label $a$. Set $g=0$ on the tail. Each reading differs by at most $(2k^2+1)R/n$ for bounded entries of size one. Correct exactly by a linear combination of the conjugate rows, multiplying each error by $2j+1$. There are at most $(2k)^5$ rows, and conjugation gives a real function. Given a solution take $G=F/P\bmod V$ in (2). The sign of reversal is absorbed by $Y^k$. This proves part 1 and works also at any smaller $J$ whenever the corresponding moment targets are known.

In reverse, average $g$ over the interval of a period for each site of that period, putting zero on the tail. The same error bound holds. To remove **all** other chains of $S$, first convolve with
$$
            \prod_{s\in S\setminus A}
                   \big(U_s(X^R)/s\big)^{m_s}.                    \tag{5}
$$
These are nonnegative averages. Every omitted $s$ is coprime to $R$, so $z^R$ still has order $s$ at a primitive $s$th root $z$. The product gives the needed $m_s$ zeros there. All shifts are multiples of $R$ and the total width $W$ is at most $(2k)^5 R$. Keep the result only on $[0,n)$. Changes of any retained or ordinary reading are $O((2k)^8 R/n)$ by the derivative estimate and the mass lost from the end.

For an omitted reading the full convolution gives zero. To bound the discarded tail we need Legendre polynomials slightly beyond one. Iteration of Markov's inequality [6] followed by Taylor expansion at one gives
$$
           |L_j(1+v)|\le \sum_{i=0}^j\frac{(j^2v)^i}{i!}
               \le e^{2j^2W/n}\qquad(0\le v\le2W/n).
$$
This is at most two eventually by §2. The omitted reading therefore costs at most $2W/n$ on truncating, since every entry has absolute value at most one.

Use all the rows through the listed degrees of $B=P_S V_S$, including all $k$ ordinary rows. On sites the normalized Gram matrix differs entrywise from the diagonal matrix above by at most $(2k)^{10}/n$ eventually. For equal frequencies use a Riemann sum. Otherwise use summation by parts and the bounded partial sums $O(st)$ for ratios of distinct frequencies of orders $s,t$ (one allowed). Inversion, for instance by a Neumann series in max row sum after scaling, gives a real correction of sup norm at most $(2k)^{30}R/n$ for large $k$. Starting with a representative within $\delta/16$ of the infimum, this leaves at least $3\delta/4$ slack. If needed average with signed reversal. Compatibility of the targets follows from (2) and the zero extensions.

### 4. Integral extension

Write $P'=P_S$ and $V'=V_S$. The simple products on distinct chains have coprime periods and are comaximal over the integers. Explicitly, if $da\equiv1\bmod q$ then $U_d(X)U_a(X^d)=U_{da}(X)\equiv1\bmod U_q(X)$. This also gives comaximality for powers of the factors. Thus choose $G'$ modulo $V'$ equal to $G/(P'/P)$ modulo $V$ and zero on the omitted chains. The indicated denominator is a unit. The omitted odd chains have multiplicity at least $T$ in $U_n$ modulo two at each of their roots, enough for $b_s+1$ by (1). An omitted dyadic chain has the stated room in $T-1$. Consequently $G'\equiv U_n/P'$ modulo $(2,V')$. All reversals agree, since $P'/P$ is reciprocal in its own degree.

Here are details of the odd integral lift of $P'G'$ modulo $B$ on the actual interval. Lift $U_n/P'$ from characteristic two using coefficients zero or one and call the lift $W_0$. It is reciprocal in grade $n-1-\deg P'$, by the same identity in characteristic two. Modulo $V'$ the difference $G'-W_0$ is twice an integral class, since this quotient by a monic polynomial is free over $\mathbb Z$. Add twice a representative of that class to $W_0$, then multiply by $P'$. In the unrestricted case use the representative of degree below $\deg V'$.

For reflection choose a representative reciprocal in grade $n-1-\deg P'$. The class to be lifted has this symmetry since division by two is unambiguous. Treat one chain at a time after division by the product of the other chains, subtracting its degree from that grade. Modulo $U_q$ at the last power $q$, a class is a vector on the $q$-cycle up to a common integer shift. Reversal invariance forces equality on exchanged pairs since the common shift under reversal sums to zero. A fixed residue solves twice the index congruent to the grade modulo $q$. If there are two such residues the grade is even and the central monomial represents one of them. At most one fixed class thus lacks a central monomial, and the common shift can make its entry even. Place the pairs and any central term in that grade, which is much larger than $q$. Multiply back and sum. Finally $P'$ contributes precisely the required sign $(-1)^k$ under reversal. Together §§3–4 give the required common remainder at $B$.

### 5. Price at the omitted orders

Put $K=1+\deg B\le (2k)^5$ eventually,
$$
 B_*=\prod_{\varphi(s)\le K}\Phi_s^{\lfloor K/\varphi(s)\rfloor},
 \qquad D_0=4K^3\le(2k)^{16}.
$$
As in Introduction §3, $B\mid B_*$, $Y^{k+1}\mid B_*$, and $D_0$ bounds all indices and both degrees. Use the extension there from $B$ to $B_*$, making the degree-$k$ term at one nonzero. We check that $A_0=\mathcal A_{D_0}(B)$ satisfies
$$
                A_0\le (2k)^{100} n e^{-w}.                      \tag{6}
$$
Here and below the inequality is eventual. At one the log neighbor cost is at most $O(h(k/h+\ell))$ by §2 even on counting every base separately, dominated by $k h$ after including the $n^{-k}$ term. At $s\in S$ the log contribution from one is at most $c_s+\log p$. Together with $n^{-m_s}$ this leaves at most $\log p-\log(m_s!)$, since $n^{m_s}/m_s!\ge e^{c_s}$. All same-chain neighbor logs total $O(k/h+\ell)$. The extra logs $O(m_s\log(2s m_s))$ are $O((k/h)\ell+\ell)$, which alone need not be $o(h)$. Use the factorial saving to cancel $m_s\log m_s$ up to $O(m_s)$, and use $m_s\log s=O(k/h+\ell)$ from the boundedness of $\log p\log s/\varphi(s)$. The net upper bound is $o(h)$. At mixed orders at most two one-chain neighbors occur, giving the same $o(h)$ bound.

At an omitted prime power $s=p^i\notin S$, $s\le D_0$, the cost from one is at most $c_s+\log p<h-w+\log p$. Each earlier power $t$ in $S$ contributes at most
$$
       \big(1+(1+2c_t/h)\varphi(t)/\varphi(s)\big)\log p
                  \le4\log p .
$$
There is no later one. Including $\log s$ from the price formula costs in total at most $6\log D_0$ beyond $h-w$. This proves (6).

The extension therefore consumes at most $12D_0^9 A_0/n<\delta/8$ in sup norm. Since $w\le\alpha_0 h$, the product $n\delta$ grows faster than any polynomial in $k,h$. At least $\delta/2$ slack remains. Introduction §3 gives $\exp(n\delta/64)$ exact-order words with the specified symmetry condition. This proves Theorem 2.

### 6. Finite interpretation

For rational $t>0$, in particular $t=n$ or a later integer length $N$, and fixed $G$, one can use a rational linear program with $g$ constant on $B_0$ equal cells in $x$ for every residue. Averaging a bounded representative costs $O(k^2/B_0)$ in each reading. The averaged rows and their conjugates have Gram error $O(k^2/B_0)$ from the continuous diagonal. For $0<\eta\le1$ it follows that $B_0\ge (2k)^{30}/\eta$ suffices for sup-norm loss $\eta$ on the unit ball by the same inverse bound. Equations over every primitive root can be reduced over the rationals modulo its cyclotomic polynomial. The search over $G$ for bounded readings is finite. Indeed each primitive top reading gives the evaluation of $G$ times a known nonzero constant. The inverse of the evaluation map is a fixed finite matrix on the power basis, so a coordinate bound follows, also computably by rational upper bounds on absolute values. Compactness for a fixed choice follows by weak-star compactness, or use the infimum with the indicated tolerances.

## Part C. Transporting the moments

### 1. The transfer

Keep the arithmetic data and the variables of Part B (2)–(3) fixed. Write $r=\max_{s\in A} b_s$, zero if the list is empty. Recall that $J$ ordinary moments means degrees $0,\ldots,J-1$. There are constants $C_0,C$ such that, whenever
$$
               \max(1,C_0r)\le J\le k,\qquad
               0<\rho\le1-Cr/J^2,
$$
one has
$$
                 \mathcal R_k(t/\rho;G)\le\rho\,\mathcal R_J(t;G). \tag{1}
$$
In fact after the change the mean over the residue coordinate vanishes at **every** $x$. One may impose infinitely many ordinary moment equations in the conclusion. If $r=0$ average in $x$ and multiply by $\rho$, including $\rho=1$. The parameter $t$ in (1) is real. Checking parity, divisibility and any reversal grade of a new integer length is a separate step.

The following theorem gives the analytic input. For $r=1$ the optimal first multiplier is the classical extremal problem for positive polynomials. In the Legendre case of Raikov and Beltukov [7, (36), (42), (48)] its loss from one has order $J^{-2}$. Here every multiplier through degree $r$ must agree exactly with a geometric sequence, and $r$ can grow with $J$.

**Theorem 3.** If $r\ge1,\ J\ge C_0r$, $0\le \rho\le1-Cr/J^2$, some nonnegative polynomial $K$ on $[-1,1]$ of degree less than $J$ satisfies
$$
          \int_{-1}^1 K(x)L_l(x)\,\frac{dx}{2}=\rho^l
                          \quad(0\le l\le r).                    \tag{2}
$$
Conversely, (2) with $0\le\rho\le1$ and such a polynomial implies $1-\rho\ge c r/J^2$ for an absolute $c>0$ when $J\ge r\ge1$. This lower bound concerns positive polynomial matching of the Poisson multipliers. It gives no lower bound for sign constructions or for the loss in (1) on an individual list.

**Deduction of (1).** Realize $x$ as the third coordinate of a point on the unit two-sphere with uniform probability measure. Apply spherical convolution by $K$ to $g$ separately at each residue and multiply by $\rho$. Here convolution at $u$ uses density $K(u\cdot v)$ in $v$. It preserves rotation symmetry about the third axis, contracts sup norm before the scalar multiplication, and multiplies each Legendre moment by its multiplier in (2), with zero multipliers in degrees at least $J$. This follows by the orthogonality and addition formulas [5, 14.30.8–9], since $(2l+1)L_l(u\cdot v)$ projects onto degree $l$. Thus each nonzero target of degree $l$ changes by exactly $\rho^{l+1}$ and the ordinary mean function disappears. This proves (1).

### 2. A positive kernel with corrected low multipliers

Use $\sigma=1-\rho$. It suffices to treat $\sigma=C r/J^2$ with $C$ sufficiently large and $C_0$ so large in comparison that $\sigma\le1/J$. To decrease $\rho$ further, convolve the result with a spherical Poisson kernel of the appropriate ratio of radii. For radius $0\le\rho<1$ the kernel is
$$
 P_\rho(x)=\sum_{l\ge0}(2l+1)\rho^l L_l(x)
          =\frac{1-\rho^2}{(1-2\rho x+\rho^2)^{3/2}},
$$
by applying $1+2\rho\partial_\rho$ to the Legendre generating function [5, 18.12.11]. The multiplier on each degree of the convolution is the product of those of the two kernels. For the chosen small $\sigma$, $P_\rho(\cos\theta)\asymp\sigma/(\sigma+\theta)^3$ on $0\le\theta\le\pi$.

Put $m=\lfloor(J-1)/6\rfloor$ and let $H$ be the mass-one multiple of
$$
     \left(\frac{\sin((m+1)\theta/2)}{\sin(\theta/2)}\right)^{12}.
$$
This is a nonnegative polynomial in $\cos\theta$ of degree $6m<J$, using the sixth power of a squared geometric sum. Its raw integral is comparable to $J^{10}$, by the bound $O(\min(J,1/\theta))$ on the ratio, its lower bound on $[0,1/J]$, and the radial element $\sin\theta\,d\theta/2$. Thus $H$ puts at least a fixed mass on $[0,1/J]$ and has angular moments $O(J^{-a})$ for $0\le a\le6$.

Fix a $C^6$ cutoff $\eta$ equal to one up to 1 and zero from 4 on. Write
$$
 V(\cos\theta)=\sum_{l\ge0}(2l+1)\eta(l/r)\rho^l L_l(\cos\theta),
 \qquad K=P_\rho*H+V-H*V.                                       \tag{3}
$$
Here $*$ is spherical convolution. Its degree is below $J$, since $6m<J$ and $4r<J$ for $C_0$ large enough. At $l\le r$ the multiplier is $\rho^l \widehat H_l+\rho^l-\widehat H_l\rho^l=\rho^l$, where $\widehat H_l=\int_{-1}^1 H(x)L_l(x)\,dx/2$. The first term satisfies the pointwise lower bound
$$
           (P_\rho*H)(\cos\theta)\ \ge\ c_1\,\frac{\sigma}{(1/J+\theta)^3}  \tag{4}
$$
by the mass of $H$ in the small cap and the triangle inequality. We claim the correction obeys
$$
            |V-H*V|(\cos\theta)\le C_1\,J^{-2}r^4(1+r\theta)^{-4}. \tag{5}
$$
Its ratio to (4) is at most $C_2 r/(\sigma J^2)$, since $r\le J$. This proves positivity on increasing $C$, provided the constants in (5) are uniform. The remaining argument gives that uniformity with only six derivatives of the cutoff.

### 3. Estimating the correction

For smooth frequency localization on spheres compare Narcowich, Petrushev and Ward [8, §2, Theorem 2.2]. We include the calculation because the low-frequency multiplier $\rho^l$ varies even on the first part of the list.

Telescope $\eta(l/r)$ using $\eta(l/b)-\eta(2l/b)$ at $b=r,r/2,\ldots$ down to a bounded initial piece. The coefficients $a_l$ of one such block in the $(2l+1)L_l$ basis include $\rho^l$, are supported at $l\asymp b$ and have $q$-th differences $O_q(b^{-q})$ through $q=6$. This follows by the product rule and $\sigma b\le1$. Bounded $b$ costs only absolute constants throughout.

Multiplying a block by $1-x$ replaces $a_l$ by
$$
        -\frac{l\Delta^2 a_{l-1}+\Delta a_l}{2l+1},
              \qquad \Delta a_l=a_{l+1}-a_l .
$$
Use the three-term recurrence [5, §18.9] and omit the first summand at zero. Each application gains $b^{-2}$ in the difference bounds up to two fewer differences, by the discrete product rule on the enlarged support. For a block $W$ we get $\|W\|_\infty=O(b^2)$ and $\|(1-x)^3 W\|_\infty=O(b^{-4})$ using $|L_l|\le1$. Along every unit-speed great circle both are trigonometric polynomials of degree $O(b)$, so derivatives of orders one and two cost at most factors $O(b)$ and $O(b^2)$ by Bernstein's inequality [9, Theorem 1.1] applied once and twice.

At angular distance $\theta\le1/b$ from the pole this gives a second derivative $O(b^4)$ for $W$ itself. At $\theta\ge1/b$ divide the second polynomial by $(1-x)^3$. On a great circle $|x'|\le\sin\theta$ and $|x''|\le1$, so the derivatives of order $a\le2$ of $(1-x)^{-3}$ are $O(\theta^{-6-a})$. The resulting bound is $O(b^4(1+b\theta)^{-6})$. Summing geometrically before and after $b\theta=1$ gives $O(r^4(1+r\theta)^{-4})$ for second derivatives of $V$.

The average of the first directional derivative at the evaluation point over all geodesic directions is zero. At travel distance at most $\beta$ the second derivative estimate increases by a factor at most $(1+r\beta)^4$, by the triangle inequality. Average the Taylor remainder against $H$. Its factor $\mathbb E_H\beta^2(1+r\beta)^4$ is $O(J^{-2})$ by the six angular moments. This proves (5).

### 4. Necessity for (2)

The case $\rho=1$ is impossible already at $l=1$ by absolute continuity. We may assume $0<\sigma\le c_0/r$ with $c_0$ small, since otherwise the lower bound is immediate. Form $D_r$ as for $H$ with $J$ replaced by $r$. It has degree at most $r-1$, is $\gg r^2$ on $[0,1/r]$ in angle, and everywhere is $O(r^2(1+r\theta)^{-12})$, with constants also covering bounded $r$. The integrals against $K$ and $P_\rho$ agree on $D_r$ and $(1-x)D_r$ by (2). Therefore
$$
          \int K D_r\gg r^2,\qquad \int (1-x)K D_r\ll \sigma r
$$
in the normalized measure. For the first bound $P_\rho$ puts fixed positive mass on $[0,1/r]$. For the second use $1-\cos\theta\le\theta^2/2$ and $\theta^3P_\rho(\cos\theta)\ll\sigma$ inside the angular integral.

Every nonzero nonnegative polynomial of degree at most $2J$ on $[-1,1]$ has mean distance from 1 at least $c'/J^2$ when used as a density. Markov's inequality [6] at a point of maximum gives an integral at least a constant times the maximum divided by $J^2$, so an endpoint interval of sufficiently small constant times $J^{-2}$ gets at most half the mass. Apply this to $KD_r$ and compare the two integrals. This gives $\sigma\gg r/J^2$.

## Part D. One test and a progression of lengths

### 1. Statement

For $Y=X-1$ let $T_M(n,k)$ ask for an actual length-$n$ sign polynomial $F$ with
$$
             F\in(Y^k,X^M-1)\subset\mathbb Z[X].                    \tag{1}
$$
As in Part A this condition alone imposes no symmetry. We can also require reflection of sign $(-1)^k$ in both (1) and the conclusion. For unrestricted input we can exclude both reflections on output.

At $M>\max_{1\le j\le k}\binom nj$ a pass forces ordinary order at least $k$ immediately by Part A §1. The log cost of this cutoff has order $k\log n$ in our range. We reduce the log cost by allowing an increase of length along a progression.

Use the parameters of Part B with $C\ge2$ fixed, $w=(C+2000)\log(2k)$, $h=\log n\ge\frac12\sqrt{k\log(2k)}$, $k\to\infty$. Use the optional dyadic omission when possible. Put
$$
 L_2=k+\sum_{s\in S,\ s\text{ dyadic}}m_s\varphi(s),\qquad
 D_2=2^{\lceil\log_2(1+L_2)\rceil},\quad
 D=D_2\operatorname{lcm}\{s\in S:s\text{ odd}\}.
$$
Empty lcms are one. Write $r=\max_{s\in A} b_s$, zero for the empty list.

**Theorem 4.** There is an explicit choice of one level $M$ with
$$
                 \log M=O_C(k\log\log(3k))                       \tag{2}
$$
having the following consequences, eventually. Every solution of order at least $k$ at $n$ passes. Conversely, if $T_M(n,k)$ holds, the divisibility conditions in Part B (1) hold and for **every** $N>n$ with
$$
 \begin{split}
 N&\equiv n\bmod 2D,\qquad
 1-n/N\ge 4k^{-C}+O\left(\frac{1}{(1+k/h)(\log\log(3k))^2}\right)
 \end{split}                                                     \tag{3}
$$
there are at least $\exp((N-n)/128)$ exact-order-$k$ sign solutions at $N$. The $O$ term in this sufficient condition means the displayed fraction multiplied by one sufficiently large positive absolute constant. When $r=0$ the big O term can be deleted and $\log M=O_C(\log^2(2k))$. A pass in that case needs no large-modulus enforcement of extra ordinary moments.

The assertion includes all compatible larger lengths, without an upper bound on $N/n$. When $h\ge(1+\gamma)\sqrt{k\log k/2}$ with fixed $\gamma>0$, $D\le n^{(1+\gamma)^{-2}+o(1)}$, so some such length is $(1+o(1))n$. This last assertion need not follow from the step estimate near the minimum logarithmic scale itself. The result gives no decision at the original $n$ on a positive cyclic test. No efficient search through the capacities in (1) is implicit. Indeed $M$ may exceed $n$.

### 2. Level and extraction

If any odd prime power $s$ with $c_s>h$ fails to divide $n$, take that $s$ for $M$. A sign pass is then impossible. Its value at a primitive $s$th root is divisible there by $Y^k$ evaluated at that root, hence vanishes by the norm as in Part B §2, which would force $s\mid n$ modulo two. For this branch even the conditions in Part B (1) are impossible. Otherwise use the following construction, whether or not the binary divisibility holds.

Use any integer $1\le J\le k$. Put
$$
   Z=\prod_{s\in A}\Phi_s^{m_s},\qquad
   u_p=\sum_{s=p^i\in A}m_s.
$$
For each odd base with $u_p>0$ take exponent one if $u_p=1$, and otherwise
$$
           a_p=u_p+1+\left\lfloor\frac{k-2}{p-1}\right\rfloor.    \tag{4}
$$
Here $u_p=1$ means just the simple factor $\Phi_p$. At two take the exponent of $D_2$, or the maximum of it and (4) if $u_2>1$. Let $M_0$ be the resulting product. If $J=1$, set $M=M_0$. Otherwise multiply $M_0$ by the least nonnegative power of two making $M>n^J$.

Every pass then has ordinary vanishing through degree $J-1$. Degree zero is automatic. A first nonzero Taylor coefficient of degree $i<k$ must be a multiple of $M$, since the cofactor multiplying $X^M-1$ in (1) must vanish to order $i-1$ and the derivative of $X^M-1$ at one is $M$. For $1\le i<J$ its size is at most $\binom n{i+1}\le n^J$.

Most importantly
$$
                  X^M-1\in(Y^k,2Z).                              \tag{5}
$$
For this claim divide $U_M(1+Y)$ by $Z(1+Y)$ over the rationals. Through degree $k-2$ the coefficients are **even integers**. To see it check each prime locally.

* Only the bases in $Z(1)$ can cause denominators. If an odd base has exponent sum one, $U_M$ already contains $\Phi_p$, and the remaining factors of $Z$ have unit constant at $p$.
* For $p$ with $u_p>1$ use $\nu_p(\binom M{j+1})\ge\nu_p M-j/(p-1)$, since $\nu_p(j+1)\le j/(p-1)$. Each $\Phi_{p^i}(1+Y)/p$ has constant one and degree-$a$ coefficient of valuation at least $-a/(p-1)$, by reduction modulo $p$ before division, where the cyclotomic polynomial becomes $Y^{\varphi(p^i)}$. This coefficient bound is closed under products and power-series inversion with unit constant. The quotient therefore has degree-$j$ valuation at least $\nu_p M-u_p-j/(p-1)$, positive by (4).
* At two with $u_2=0,1$ divide out the one factor $X+1$ first if present. In characteristic two $U_M$ has order $2^{\nu_2 M}-1$ at one. Thus through the stated degree all terms remain even, also after division by the odd-base factors.

Multiply the truncation by $YZ$ to obtain (5). The construction is designed to avoid paying (4) at simple primes.

Write
$$
                 F=H+2ZB,\qquad Y^k\mid H,\quad H,B\in\mathbb Z[X].
$$
The polynomial $H$ can have high degree. At each active root it agrees with $F$ through degree $b_s$. The norm argument forces all readings of $H$ below that degree to vanish, since their magnitudes are bounded using $F$. Thus $P=P_A$ divides $H$ and $H\equiv U_n\bmod2$. In particular $T>k$ and both divisibilities in Part B (1) hold. Each omitted odd chain ends in a divisor of $n$, and dyadic omission includes the needed binary inequality.

Use $G=H/P\bmod V_A$. It has the parity required by Part B (2). For prescribed reflection, signed reversal in grade $n-1$ preserves $F$ and $Y^k$ divisibility and takes $Z$ to a unit times itself over Laurent polynomials. Thus the difference of $H$ and its signed reversal is divisible by both $Y^k$ and $Z$, hence by their product (by ordinary factorization, even though the ideals need not be comaximal). Divide by $P$ to get exactly the second part of Part B (2). Finally the forward direction of Part B §3 with $J$ ordinary moments gives
$$
                     \mathcal R_J(n;G)\le1+(2k)^{30}R/n.          \tag{6}
$$
This is one common answer for all retained residues and derivatives.

### 3. Price and length change

For the narrow window of Part B, there are $O_C(\log(2k))$ active bases and $\sum_p u_p\log p=O_C((k/h+\log(2k))\log(2k))$. Here the cardinality argument uses only the absence of the first exclusion in §2 and the assumed lower bound on $h$. Summing $\log p/(p-1)$ up to $\log^2(2k)$ costs $O(\log\log(3k))$ by the prime number theorem or the factorial bound in Paper XII, Part D (10). The remaining active primes contribute $O_C(1)$ by monotonicity. Consequently
$$
              \log M\le\max(\log M_0,Jh+\log2),
       \qquad \log M_0=O_C(k\log\log(3k)).                        \tag{7}
$$
When $r=0$ there is no repeated factor and all retained powers are simple primes, since any predecessor in a chain ending at exponent at least two has $c_s>h$. Hence $\log M_0=O_C(\log^2(2k))$.

For $r>0$ we have $h<k\log2$ and $r\le 2k/h$. Choose
$$
             J=\lceil(1+k/h)\log\log(3k)\rceil.
$$
This is eventually below $k$ and above $C_0r$ in Part C. For $r=0$ use $J=1$. Both give the claimed price. More generally any $\max(1,C_0r)\le J\le k$ permits the sufficient increase
$$
        \lambda=1-n/N\ \ge\ 4k^{-C}+C_1r/J^2,                     \tag{8}
$$
where $C_1$ is the constant in Part C (1), with price (7). When $J=k$ one may omit the last term by using the Poisson kernel itself to scale every degree, since no extra moments are missing. In fact the original word already vanishes to order $k$ in that case.

Keep $S,A,b_s$ fixed from $n$. Write $d=(N-n)/2$, a multiple of $D$. Then
$$
           U_N=X^d U_n+(1+X^{n+d})U_d .
$$
Modulo two $U_d$ contains $P_S V_S$ by the definition of $D$, since its multiplicity at each required odd order is at least $D_2>k$ and at one at least $L_2$. Therefore $G_N=X^dG\bmod V_A$ meets the new parity and any reversal test with grade increased by $2d$.

Apply Part C (1) at $\rho=n/N$ to (6), and shift the residue coordinate forward by $d$. This multiplies every top reading at $z$ by the needed $z^d$ since all lower readings there vanish. At $N$ we have continuous sup norm at most
$$
                   (1-\lambda)(1+(2k)^{30}R/n)
                              \le 1-\lambda/2 .
$$
Use Part B §§3–5 with $\delta=\lambda/2$. This works unchanged with the old lists. Indeed the integral argument just used the new congruence and grade. The errors in the discrete comparison decrease to $O((2k)^{30} R/N)$. In Part B (6) the unnormalized price is nonincreasing with $N$, so the bound $(2k)^{100}n e^{-w}$ still suffices before division by $N$. All remaining size guards hold also at larger lengths, since $N\delta$ dominates any fixed polynomial in $k,\log N$ uniformly. This gives the asserted count.

Finally the odd powers beyond primes contribute $o(h)$ in $\log D$, the binary term $O(\log(2k))$. Among primes we have $p\le (k\log h/h)+o(h)$ using $c_p\ge h-w$ and $p=O(h)$. The prime number theorem and monotonicity of $\log h/h^2$ give the claimed step estimate. Taking the first compatible increase satisfying (3) incurs at most $2D$ extra sites.

### 4. A lower comparison

The log price in (2) cannot be $o(k)$ if **a pass alone** is to imply order at least $k$ on this progression in the unrestricted case. More precisely some sequences away from the least logarithmic scale require at least $(\log2+o(1))k$.

Use Part A §§2–8 with its fixed $\epsilon\in(0,1/4)$, before the final diagonal. Thus $h\sim(1+\epsilon)\sqrt{k\log k/2}$, $k\log 2-u h=(1/10+o(1))h$, $u=o(h)$, and $T$ is the least power of two greater than $k$. The binary allowance $T-1-k$ is exactly one short of $\sum_g g\lfloor u/g\rfloor$ over dyadic $g$. Every $M<2^{k+u-2}$ passes separately. For any compatible $N$ between $n$ and $2n$, $\nu_2N=\nu_2n$ since $D_2$ is a power of two greater than $k$ and hence $T\mid D_2$. We still have $N^u<2^k$ because the increase in $u\log N$ over $u\log n$ is at most $u\log 2=o(h)$. Thus the binary obstruction in Paper XII, Part E (1) still forbids order $k$. For clarity, $N^u<2^k$ forces all $\lfloor u/g\rfloor$ zeros at each order $2g$ as in Part A §4, exhausting one more degree than is available. There are compatible lengths in (3) below $2n$ by the step estimate. These lengths already fail Part B (1). The argument gives **no** such lower bound after imposing those divisibilities.

### 5. Scope

This argument extracts a common integral class from a pass, then constructs new signs after increasing the length. It does not show that the coefficients at the new length include the cyclic witness. The sufficiency claim uses the full set of chains from Part B, including derivatives at ancestors. A pass at the simple last powers alone does not supply (5) for repeated factors. This statement concerns the extraction, without claiming that the exponent choices are optimal.

## Checks, questions and references

### Finite checks

The [reproduction guide](README.md) lists the four exact-arithmetic programs. The examples below test algebraic steps. Existence and the counts for growing parameters rely on the written proofs.

* **Part A.** `levels.py` divides Taylor series with powers of $Z(1)$ as common denominators. It checks 912 integral truncations in (14) and 60 simultaneous systems in §7, including multiplicities at three and five. There are 12 choices of the valuation and matching length in these systems, each tested with five odd cofactors. At $x=3,T=128,k=92,a=79$, the first index in (8) is 64, whereas $a-S=61$. Using the final linear segment everywhere would give a wrong answer.
* **Part B.** `chains.py` checks 24 integral extensions on chains with last powers $8,9,25,7$. They include both reflection signs and six lifts with two fixed labels on the even cycle. In 60 further cases exact division checks (5) with multiplicities one to three. Without coprimality, $R=s=3$ gives a nonvanishing reading.
* **Part C.** `kernel.py` uses $u=(1+x)/2$ and $\eta(1+3v)=1-v^7\sum_{i=0}^6\binom{6+i}{i}(1-v)^i$ on $0\le v\le1$. The derivatives through six match at both ends by the binomial series. For $\rho=1-Cr/J^2$ it checks the first $r+1$ multipliers of (3) by exact integration. At $J=55,79,97,115$ and $r=1,2,3,5$, the construction with $C=320$ has positive Bernstein coefficients on a finite subdivision of $[0,1]$. At $C=1$ the program finds a negative value in each case. The first constant also fails in a larger example. At $J=325,r=1,C=320$ the value at $u=26/64$ is negative. Theorem 3 uses unspecified absolute constants.
* **Part D.** `transfer.py` checks division and evenness through Taylor degree $k-2$ in 400 cases, with ten orders between 3 and 67. At $k=8$ and $M=3^2\cdot2^{10}$, $U_M/\Phi_3^2$ has a nonintegral coefficient in degree two at one. With $Z=X+1$ and $M=8$ the quotient has an odd coefficient in degree six. There are 66 grade translations with repeated binary and ternary factors and a simple quinary factor. Removing one factor of three from the step gives 21 failures in 22 further checks.

### Questions

For which lengths can one bridge the gap between the two norm bounds in Theorem 2? Can the log cost in Theorem 4 be reduced to $O(k)$? Which lower bounds persist if one first discards lengths failing the divisibility conditions in Part B (1)?

### References and attribution

1. J. Buhler, S. Golan, R. Pratt and S. Wagon. [Littlewood polynomials, spectral-null codes, and equipowerful partitions](https://arxiv.org/abs/1912.03491v1). Mathematics of Computation 90 (2021), 1435–1453.
2. S. Wagon, D. Reeves, Claude, Astra and contributors. [Equipow](https://github.com/dreeves/equipow/blob/68e7ca744dd91652afc6b55f2941337915b00691/index.html). See also [the cyclic divisibility condition](https://github.com/dreeves/equipow/blob/68e7ca744dd91652afc6b55f2941337915b00691/index.html#L1252-L1258).
3. OpenAI Codex, Alext512's Research Lab. Littlewood polynomials [VI](https://github.com/alext512/littlewood-polynomials/blob/v1.11.0/papers/arithmetic-test/arithmetic-test.md), [VIII](https://github.com/alext512/littlewood-polynomials/blob/v1.11.0/papers/exact-orders/exact-orders.md), [IX](https://github.com/alext512/littlewood-polynomials/blob/v1.11.0/papers/binary-range/binary-range.md), [XI](https://github.com/alext512/littlewood-polynomials/blob/v1.11.0/papers/joint-primes/joint-primes.md) and [XII](https://github.com/alext512/littlewood-polynomials/blob/v1.11.0/papers/remainder-rounding/remainder-rounding.md).
4. A. Fiori, H. Kadiri and J. Swidinsky. [Sharper bounds for the Chebyshev function](https://arxiv.org/abs/2204.02588v3). We use the prime number theorem.
5. NIST Digital Library of Mathematical Functions. [Table 18.3.1](https://dlmf.nist.gov/18.3#T1), [inequality 18.14.1](https://dlmf.nist.gov/18.14#E1), [recurrence relations](https://dlmf.nist.gov/18.9), [generating function 18.12.11](https://dlmf.nist.gov/18.12#E11) and [spherical harmonics 14.30.8–9](https://dlmf.nist.gov/14.30#E8).
6. V. Totik and Y. Zhou. [Sharp constants in asymptotic higher order Markov inequalities](https://www.math.u-szeged.hu/pot/Markovk.pdf), equation (2).
7. I. O. Raikov and Y. M. Beltukov. [The kernel polynomial method based on Jacobi polynomials](https://arxiv.org/pdf/2407.03328v1#page=6), §§3–4. In the Legendre case use $\alpha=\beta=0$.
8. F. Narcowich, P. Petrushev and J. Ward. [Decomposition of Besov and Triebel–Lizorkin spaces on the sphere](https://people.math.sc.edu/pencho/Publications/NPW-Sphere-JFA-2006.pdf#page=4). Journal of Functional Analysis 238 (2006), 530–564.
9. H. Queffélec and R. Zarouf. [On Bernstein's inequality for polynomials](https://arxiv.org/pdf/1903.10801v1#page=3), Theorem 1.1.

**Contributions.** Claude Opus 5.5 formulated the family of cyclic tests with capacities for this project and gave the elementary exactness bound in Part A §1. Work by OpenAI models at the lab developed the common integral prescription at prime powers, the use of earlier derivatives on a chain and the extension and counting methods of Paper XII. Internal AI review contributed the $\Phi_3,\Phi_9$ compatibility example, the bound for the discarded tail and the negative example at $J=325$.

**Authorship and reuse.** OpenAI Codex developed the proofs, code and exposition with the AI contributions above. Separate AI sessions provided internal mathematical review, editing and additional checks. This AI-authored preprint has had no human peer review. [alext512](https://github.com/alext512), founder and research director of Alext512's Research Lab, set the research priorities and oversees publication. The lab dedicates its original material to the public domain under [CC0 1.0](https://creativecommons.org/publicdomain/zero/1.0/). Third-party work retains its own terms.
