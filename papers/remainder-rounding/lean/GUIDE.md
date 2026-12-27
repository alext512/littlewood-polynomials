# Reading the Lean proofs of Littlewood XII

[Paper](../remainder-rounding.pdf) · [Mathematical source](../remainder-rounding.md) · [Rebuild](README.md) · [Inputs and credit](INPUTS.md)

A length-$n$ word gives a polynomial $f=\sum_{i<n} f_i X^i$ with $f_i=\pm1$. Its order is the multiplicity at one. Exact order $k$ means $(X-1)^k$ divides $f$ and $(X-1)^{k+1}$ does not. A prescribed remainder modulo a product of cyclotomic powers fixes the Taylor coefficients below the given multiplicities at every corresponding primitive root. The problem is to realize these conditions by **one word**. A separate solution of each row need not supply one common solution.

| Goal | Start in the paper | Start in Lean |
|---|---|---|
| Count words retaining a given class | [A, pp. 5–11](../remainder-rounding.pdf#page=5) | [`XII.theorem_one`](XII/PartA.lean) and [`XII.retaining`](XII/CheckA.lean) |
| See what loss of one mixed order can do | [B, pp. 12–16](../remainder-rounding.pdf#page=12) | [`XII.theorem_two_powers`](XII/PartB.lean) and [`XII.printed_examples`](XII/CheckB.lean) |
| Reserve a fixed set of correcting signs | [C, pp. 17–20](../remainder-rounding.pdf#page=17) | [`SignReserve.coordinate_statement`](SignReserve/Statement.lean) and [`SignReserve.from_data`](SignReserve/FromData.lean) |
| Round while controlling all intervals | [D, pp. 21–25](../remainder-rounding.pdf#page=21) | [`LocalXII.theorem_four` and `theorem_four_full`](LocalXII/TheoremD.lean) |
| Query a sign with no given remainder | [E, pp. 26–28](../remainder-rounding.pdf#page=26) | [`LocalXII.Spec.theorem_five` and `both`](LocalXII/TheoremE.lean) and [`LocalXII.Reader.partE`](LocalXII/ImageAcceptance.lean) |

To find a declaration, search [AB.tsv](AB.tsv) or [CE.tsv](CE.tsv). The module `XII.CheckA` is the file `XII/CheckA.lean`. The fourth column is a one-based line number. The indexes cover named declarations, while the two replays start from all logical declarations in their respective import closures. Import [`XII.Statements`](XII/Statements.lean) for A–B. For C–E import the modules above or [`LocalXII.RequestComplete`](LocalXII/RequestComplete.lean) for the combined solver charges. The audit modules add commands that print statements and axiom sets.

## Translating the statements

* In A–B a polynomial of grade $n-1$ may have leading zeros. Oddness refers to **all** $n$ coefficients. In C–E a function on natural numbers represents a word on $0\le i<n$ via `SignReserve.pack n f`. Values at larger arguments play no role.
* The Taylor coefficient of degree $j$ at $z$ is $\sum_{i\ge j}\binom ij f_i z^{i-j}$. Lean uses Hasse derivatives or the coefficients of a Taylor shift. The monic remainder operation is `%ₘ`. [`XII.Common.jet_all`](XII/AllPairs.lean) relates the two descriptions.
* Reflection of sign $\sigma$ means $f_{n-1-i}=\sigma f_i$ for every site. At exact order $k$ this forces $\sigma=(-1)^k$. Part A uses a Boolean for the request. In D–E, `some σ` requests reflection and `none` allows general input and excludes **both** reflections in the constructed word.
* The letters are local to the part. In A, $B=(X-1)F$ when applying the finite lemma. In C the Lean argument `B` denotes unavailable sites. In D, $B$ is the input product, $G$ is the gcd of dilations and $I=\gcd(B,G)$. In E, $B$ is a real lower bound on length.

## A. A finite sufficient condition

Take even $n$ and $0<k<n$. Let $Y=X-1$. [`XII.finite_pass`](XII/CheckA.lean) expands the test at radius $c$. One integral $H$ with odd coefficients, divisible by $Y^k$, and one real $W$ with $|W_i|\le c$ have the same remainder modulo $F$. For a reflected request $H$ must have sign $(-1)^k$. Averaging gives this sign for $W$ as well. A word of order **at least** $k$ satisfying the request passes the outer test at $c=1$. The requested sign stays fixed even for higher orders.

1. [The list](XII/List.lean) starts with $Y^k$. For $q=p^a>1$, let $c_q=k\log p/\varphi(q)$ and take the largest $0\le j\le k$ with $n^j/j!<\exp(c_q)$ as $b_q$. The inequality is strict. Put $\ell=\log(2k)$. Include $\Phi_q$ just when $c_q\ge\ell$, with one copy if $b_q=0$ and $b_q+2$ otherwise. For distinct primes $p,q$ and $i,j\ge1$ include a single $\Phi_{p^i q^j}$ just when $b_{p^i}\log q/\varphi(q^j)+b_{q^j}\log p/\varphi(p^i)\ge\ell$. Include no other factors. [Forcing](XII/Forcing.lean) gives the necessary divisibility and the obstruction modulo two.
2. [`F167.polynomial_reconstruction`](F167/Polynomials.lean) is Lemma 1 for an arbitrary positive-degree list whose multiplicities decrease weakly under divisibility. Use the parameters below with this product as $B$. The lemma assumes $n\ge18D^7$ and $\Delta\le1$. With the common odd and real data at radius $1-\Delta$ it counts at least $\exp(n\Delta/8)$ representatives. The reflected count needs both lifts reflected and $n$ even.
3. For Theorem 1 apply the lemma to $YF$. [`XII.finite_conditions`](XII/CheckA.lean) includes $n\ge(2k)^4$, $18D^7\le n$, $\delta=2\Delta\le1$ and **both** inequalities of A (13). The extra copy at one lets the [correction](XII/Correction.lean) make the degree-$k$ coefficient nonzero while keeping the original class modulo $F$. At radius $1-\delta$ each passing class therefore gives at least $\exp(n\delta/16)$ words of exact order $k$. The unrestricted count can exclude both reflections. The prescribed count uses the requested sign.
4. [`XII.theorem_one`](XII/PartA.lean) puts an absolute exponent $e$ **before** the choice of a fixed $C>0$. For all sufficiently large even $n$ the guards and $\delta\le (2k)^e(\log n)^3/n$ hold for every positive $k$ with $k\log(2\log n)\le C(\log n)^2$, including bounded orders. Eventually every possible positive order lies in this window with $C=4$. The finite implication uses the explicit tests even when the eventual threshold is unknown.

### Evaluating the finite bounds

Write $B=\prod_s\Phi_s^{m_s}$ with $r=\deg B$. For Theorem 1 use $B=YF$, so $m_1=k+1$. Put $C(j)=r2^r(j+r)^r$. Among the powers of two $D\ge \max(2,r,\max\{s:m_s>0\})$, take the first that satisfies

$$
2^D>(1+2(D+1)C(D))^r.
$$

Put $W_0=\lceil\log_2(1000nrC(n))\rceil$ and $E=100rW_0$. For each $1\le s\le D$ take the product below over $t$ with $m_t>0$ for which $s/t$ or $t/s$ is a prime power $p^a$ with $a\ge1$. The prime $p$ belongs to that pair. Use $\varphi(1)=1$.

$$
A_s=s^{m_s+1}\left(\frac{6\max(1,m_s)}n\right)^{m_s}
\prod_t p^{\lceil m_t\min(1,\varphi(t)/\varphi(s))\rceil},
\qquad A=\max(1,\max_{1\le s\le D} A_s).
$$

Part D uses this same $A_s$ with its own $B,D$ and can restrict the maximum. In A put $\Delta=2^{32}D^{13}A^2 E^3/n$. For the exact-order step set $g=(F/Y^k)(1)$, $Z=\lfloor n/(4k)\rfloor$ and $R=\lceil n/4\rceil$. In addition to $n\ge(2k)^4$, $n\ge18D^7$ and $2\Delta\le1$, test

$$
\sum_{s>1}m_s(s-1)\le n/4,\qquad
\frac{4g\,2^k}{R Z^k}\le\Delta.
$$

[`XII.Compute.check_iff`](XII/Rational.lean) checks the finite comparisons exactly. Under these guards and for $c\le1$, [`XII.Binary.implementation`](XII/IntegerResult.lean) gives $k\le\deg F\le16k^2$ and combines a bounded-digit arithmetic test with the real remainder image. Given the coefficients of the monic modulus, the arithmetic test uses a parity calculation and elimination modulo two after a test modulo four. Its polynomial bit bound counts storage for tables, powers and elimination. This leaves the search for a suitable class and the cost of the real interval program open. A pass at the outer radius alone need not settle the question.

## B. A counterexample at a fixed class

Fix $P=p^a$ and $Q=q^b$ with distinct primes, $a,b>0$ and $q$ odd. Fix $0<\gamma<2\log p/\varphi(P)$. Here $r$ is a new size parameter. For all sufficiently large even $r$ put $k=\varphi(Q)(r+1/2)r^2$ and $L=\lfloor r^{3/2}\rfloor$. Use the **least** $n\ge q^{r^2}$ divisible by

$$
\operatorname{lcm}(1,\ldots,L)\,(2pq)^{10\lceil\log_2(2k)\rceil}.
$$

[`XII.TheoremTwo`](XII/PartB.lean) specifies the grid and the additive $o(1)$ in $\log n-r^2\log q$. At these parameters $\Phi_{PQ}$ occurs once and $b_Q=r$, so $\Phi_Q$ has multiplicity $r+2$. The margin $\tau=\exp(\gamma r)/n$ dominates every fixed polynomial in $k,\log n$ divided by $n$, as expressed by [`XII.Family.margin_limit`](XII/Statements.lean).

Delete just $\Phi_{PQ}$ and call the remaining product $D$. [`RealPass.spec` and `Separation.spec`](XII/CheckB.lean) describe two classes on the same interval. Both have full-length odd lifts vanishing through degree $k-1$ at one and real lifts of radius $1-\tau$. The first has exact-order words with neither reflection. The second has no sign representative even modulo $D/\Phi_Q$. The first change at each primitive $Q$th root occurs in Taylor degree $r$. [`Separation.kept`](XII/Statements.lean) accounts for all other retained rows.

When $p=2$, one may also keep just $Y^k$ and the pure powers at their original multiplicities. The good class can be shared and the bad class may change. The length already admits words. The obstruction is to retaining the specified data. In the proof, [integer polynomial containments](XII/Factor.lean) give the required steps at neighboring orders, and the lift estimates use the actual grid. The formal proof does not need a general local valuation formula or a general quadrature theorem.

## C. Choosing the reserve before the target

Let $L$ be integral of degree $d\ge1$ with coefficients in $\{-1,0,1\}$, $L(0)=1$ and $L(1)=0$. Take the monic gcd $G$ of $L(X^b)$ for $1\le b\le d+1$. Put $r=\deg G$ and let $V_i$ be the column of $X^i\bmod G$ in the power basis. The target $a$ is integral with $a\equiv\sum_{i<n}V_i\bmod 2$ coordinatewise.

[`SignReserve.coordinate_statement`](SignReserve/Statement.lean) fixes $L,n$ and a set of $b$ unavailable sites. It chooses the reserve $S$ **before** the prime, the signs on those sites and the target. For a prime $d<q\le2d$ put

$$
N=32(d+1)^6,\quad M=qN+1,\quad C=M+2d^2+2d,\quad J=2dCM(1+\lfloor\log_2 n\rfloor).
$$

If $n\ge16d^2(J+b+1)$, then $S$ avoids the unavailable sites and has size at most $J$. Subtract the prescribed contribution from $a$. If the remainder has a real representation with coefficients in $[-1,1]$ on the other sites outside $S$, the signs exist. Full-interval slack $8d^2(J+2b)/n$ suffices. Setting $b=0$ gives Theorem 3. With $b=4$ and the corresponding length and full-box bounds, [`SignReserve.neither`](SignReserve/Reflection.lean) forbids both reflections by prescribing two reflected pairs, one equal and one unequal. The same reserve realizes every $2v$ with $v$ integral and representable on the interval with real mass at most $r$. This explains the need for a light discrepancy after exterior rounding.

[`Sampling.unshifted`](LocalXII/NetFinal.lean) and [`Sampling.literal`](LocalXII/NetReserve.lean) give the grids of C (5) and a reserve from them. The deterministic [construction](SignReserve/FromData.lean) uses shifted grids and the least eligible prime. Its size bounds are no larger. The two reserves need not coincide. The [logarithmic lower bound](LocalXII/Reserve.lean) assumes a multiple root of $G$ and a single set capable of representing **every** $2V_j$.

**The long example.** For $L=(1-X)(1-X^2)(1-X^4-X^8)$ and $n=4\cdot13^{30}$, [`Demo.Modular.rank_test`](LocalXII/ModLiteral.lean) gives rank 141 over the field of order 101 on 144 coordinates. [`Demo.Tracks.long_check`](LocalXII/LongCheck.lean) uses one placement of 171,864 reserved sites for 48 challenges. For every resulting word the sums against $1,i,(-1)^i$ vanish and the sum against $\binom i2$ is nonzero. This gives exact order two. [`Demo.four_block`](LocalXII/ExampleOrder.lean) computes twice the second binomial moment of an unchanged `+--+` block as 4. The [corrected Python program](../checks/reserve.py) uses 2 for the moment and tests its formula against individual sites. Lean treats the mathematical example independently of the Python implementation.

## D. What the constructed signs preserve

Take $B=\prod_s\Phi_s^{m_s}$, $L,G$ as in C and an integer $D\ge2$ bounding $d,\deg B$ and the indices of its factors. [`Slack`](LocalXII/Realized.lean) uses an odd integral lift $H$ and a real lift $W$ of the same class at $B$, with $|W_i|\le1-\delta$ and $0<\delta\le1$. For prescribed reflection, $n$ must be even and **both** lifts must have that sign. Here the input need not vanish at one.

* For [`theorem_four`](LocalXII/TheoremD.lean), $A\ge1$ bounds the prices in D (1) at indices where the multiplicity in $G$ exceeds that in $B$. The empty set permits $A=1$. The prices include absent input rows and both directions of prime-power ratios, with ceilings as in the paper. `theorem_four_full` uses the full maximum. Its support condition says $m_s=0$ for $s>D$. The truncated product `layers D m` then equals `F167.base m`.
* One may use $P_0(D)=(2D)^{90}$. Assume $n\delta\ge P_0(D)(A+\log(2/\delta))$. [`Realized`](LocalXII/Realized.lean) retains the class modulo the monic $I=\gcd(B,G)$, allowing $I=1$. If $B$ divides $L$ and the multiplicities decrease weakly under divisibility, $I=B$. The first $k$ Taylor coefficients at one are retained when $Y^k$ divides both products. For **exact** order $k=m_1$ require $Y^k\mid H$, $Y^{k+1}\mid G$ and the prescribed sign $(-1)^k$ if reflected.
* The same word works for every interval $[i,j)$ and every row $u_t=\lambda V_t^G$ bounded by one on the whole interval of $n$ sites. The bound for the absolute sum of $u_t(f_t-W_t)$ over $[i,j)$ is $P_0(D)(A+\log(2/\delta)/\delta)$. See [totals and residue classes](LocalXII/Rows.lean) and the [obstruction for arbitrary subsets](LocalXII/RowEnd.lean). The reciprocal slack multiplies only the logarithmic term.
* [`extend`](LocalXII/Extension.lean) treats an intermediate cyclotomic product as well. [`round_explicit`](LocalXII/Finite.lean) gives the finite block construction. The two steps first extend the common data and then round cuts independently, using C on local blocks. See [the folded obstruction](LocalXII/Obstruction.lean) for the need to impose the reflection condition on the odd lift.

**One site or the full word.** [`Reader.rational_site`](LocalXII/ImageBudget.lean) uses the original remainder, a fraction $a/q=1-\delta$ and a callback for the exact rational prefixes $\sum_{i<b}W_iV_i^G$. The correctness hypotheses use $H$. The query itself needs only its remainder. `Reader.three` gives agreement if two callbacks agree at $n$ and the two selected cuts for that site. Charge for the sizes and retrieval of these data. [`Reader.full_word`](LocalXII/FullRun.lean) can start by solving for a real representative. Its discrepancy refers to that chosen vector. An arbitrary feasible vector need not support fast prefix queries.

[`Reader.partD_inner`](LocalXII/ImageInner.lean) returns to A's actual product $F$ and its eventual window. A relation of polynomial size depending only on $k$ is chosen before the window constant and length. With the possibly larger polynomial allowance times $\log(2n)/n$, the algorithm gives a word retaining the passing class, of exact order $k$ and with the requested symmetry convention. This constructive argument gives no count and does not find the class or the auxiliary relation.

## E. A sign from the length and order

Take $k\ge1$, $n\ge1$ and $T=2^{\nu_2(n)}$. [`Spec.necessary`](LocalXII/Necessary.lean) infers $T>k$ and $n\ge B$ from any word of order at least $k$. With $T>k$, put $e=T-1-k$ and take $r$ least positive with $\sum_{g=1,2,4,\dots}g\lfloor r/g\rfloor>e$. Then [`Spec.maxB`](LocalXII/PricesE.lean) gives the following attained maximum for the [scale defined by a supremum](LocalXII/Break.lean).

$$
B=\max\left(2^{k/r},\max_{q=p^a\ {\rm odd},\ q\nmid n} p^{k/\varphi(q)}\right).
$$

[`Reader.rejected`](LocalXII/ImageE.lean) rejects $T\le k$. Passing this first test alone does not ensure existence. The [first extension](LocalXII/ShieldJoin.lean) secures a nonzero leading Taylor coefficient at one. The [second extension](LocalXII/Survival.lean) keeps it. [`Spec.finite_signs`](LocalXII/FiniteE.lean) gives separate finite hypotheses for the two stages. The length payment for the auxiliary degree is separate from the elementary factor $B$. All three routes below require $T>k$ and produce one exact-order word per mode. Choose reflection $(-1)^k$ or exclude both. The bounds include initialization. The bit interpretation uses the [cost model](COST.md).

| Data | Additional length condition | Per-sign bit cost |
|---|---|---|
| [A supplied relation](LocalXII/ImageAcceptance.lean) of degree $d$ | $n\ge\max\{(2k)^{4716}B,(2d)^{4716}\}$ | Polynomial in $d+\log(2n)$ |
| [One string per order](LocalXII/AdviceUniversal.lean) | $n\ge(2k)^{4716}B$ | Polynomial in $\log(2n)$ with the string |
| [Generated relation](LocalXII/ImageUniform.lean) | $n\ge\max\{(2k)^{4716}B,\exp(1600\sqrt{k}\log(2k))\}$ | $\exp(O(\sqrt{k}\log(2k)))\operatorname{poly}(\log(2n))$ |

The supplied relation is any nonzero polynomial with coefficients $0,\pm1$ and order at least $k+1$. Initial zeros and either leading sign are allowed. The bound uses the **original** degree. The algorithm normalizes the polynomial and supplies both stages of prefix data internally. [`Spec.both`](LocalXII/TheoremE.lean) provides both choices of word. [`Reader.Returns`](LocalXII/ImageAcceptance.lean) identifies the word produced by the reference calculation and proves agreement of all exact replacements of the solver routines.

[`Advice.single_string`](LocalXII/AdviceUniversal.lean) gives $2\cdot64(2k)^2(1+\lfloor\log_2(2k)\rfloor)$ bits, with **one** choice for all eligible lengths and both modes. [`Advice.accept_iff`](LocalXII/AdviceDecide.lean) tests a proposed string. The counting argument supplies existence and leaves polynomial-time search open. [`Advice.lower_order`](LocalXII/AdviceSparse.lean) doubles a width-bounded order-$k$ input using disjoint copies, with a length exponent depending on its width bound.

The uniform route builds a Vandermonde relation. [`Advice.slow`](LocalXII/AdviceRates.lean) gives subpolynomial work for eventually positive $k=o((\log n/\log\log n)^2)$ at lengths satisfying the dyadic and elementary-scale conditions. For $n=ab^j$ with fixed positive integers $a,b$ and even $b$, let $\rho$ be the [maximum](LocalXII/FixedRate.lean) of $\log p/\varphi(p^{1+\nu_p(a)})$ over odd primes $p\nmid b$. Compare the [upper bound](LocalXII/FixedOdd.lean) $\log n/\rho$ with [`Advice.progressions`](LocalXII/AdviceRates.lean). Eventually both constructions work for all positive orders through $\log n/\rho-(9432/\rho)\log\log n$. For each $\epsilon>0$ the uniform resource bound is eventually at most $n^\epsilon$ throughout that range. The general gap between the necessary and sufficient length conditions remains undecided.
