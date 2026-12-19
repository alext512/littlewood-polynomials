# Symmetry fails at the maximum order

**Lean verifies counterexamples with both length and order arbitrarily large.** For each constructed length $n$, a Littlewood polynomial has exact order $k$ at one. No Littlewood polynomial of this length has higher order, and every maximizer breaks reflection. Here $k$ is even. The same lengths disprove both formulations in Buhler, Golan, Pratt and Wagon, [§6](https://arxiv.org/pdf/1912.03491#page=10) and the [closing question](https://arxiv.org/pdf/1912.03491#page=15).

Start with [Original.lean](Symmetry/Original.lean) for the conjectures, [Conclusion.lean](Symmetry/Conclusion.lean) for the family and [REBUILD.md](REBUILD.md) for reproduction. The namespace is `Symmetry` unless indicated otherwise.

## Results and quantifiers

| Declaration | What it proves |
| --- | --- |
| `disproof` | `¬ ExactConjecture ∧ ¬ AtLeastConjecture ∧ ¬ PartitionConjecture`, without hypotheses |
| `original_unbounded b` | For every bound $b$, a common $n>b$, $k>b$ with exact witnesses, an upper bound on every attainable order and no reflected witness even at order at least $k$, for both polynomials and partitions |
| `counterexample` | `Failure (lengthAt 8) 30349316`, a single specified instance |
| `family` | For every positive multiple $t$ of eight, the specified length has the residue and size below, `Failure` and `Four` |
| `unbounded` | Unbounded lengths and orders together with the four classes |
| [`FrequencyLower.frequent_failures`](Symmetry/Density.lean) | For all sufficiently large $X$, at least $X/(C\lfloor\log_2 X\rfloor)$ distinct lengths through $X$ have `Failure` and `Four`, with a fixed positive integer $C$ |

[Polynomial.lean](Symmetry/Polynomial.lean) requires an integer polynomial of degree exactly $n-1$ with every coefficient from $0$ through $n-1$ equal to $1$ or $-1$. Order at least $k$ means divisibility by $(X-1)^k$. Exact order also excludes the next divisibility. Reflection means that the coefficient at $n-1-i$ equals $(-1)^k$ times that at $i$. The exponent is the requested order. [Powers.lean](Symmetry/Powers.lean) proves both directions between divisibility and vanishing of the integer moments with exponents $0,\ldots,k-1$.

[Partition.lean](Symmetry/Partition.lean) uses a subset of $\{0,\ldots,n-1\}$ and its complement in this interval. Both have the same sums of ordinary powers up to exponent $k-1$, including equal cardinalities at exponent zero. Exact order requires unequal sums at exponent $k$. Reflection fixes the subset for even $k$ and interchanges the two sides for odd $k$.

`Failure n k` includes both maximum statements and the exclusion of every reflected sign word of order at least $k$. `Four n s` says that exactly four profiles occur among the maximizers, equally often, each for at least $2^{\lfloor n/8\rfloor}$ words. The count is on the finite cube `Fin n → Bool`. Opposite and reversed words are counted individually. Values of an auxiliary infinite sequence past $n-1$ cannot multiply the count.

## Which lengths?

For $t>0$ with $8\mid t$, use

$$
s=135488t,\quad k=28s+4,\quad N=29^{s+1},\qquad
L=\frac{511!}{29^{17}},\quad Z=(L\cdot28!)^{28},\quad A=Z\,2^{28t}.
$$

The [chosen length](Symmetry/Lengths.lean) is

$$
n=A\left(29\left(\left\lfloor\frac{3N}{58A}\right\rfloor+1\right)+18\right).
$$

It is even, $n\equiv18\pmod{29}$ and $3N\le 2n$, $3n<5N$. The product [`basic`](Symmetry/Base.lean) removes a single factor of 29 from each multiple of 29 through 511. This equals the expression for $L$ above since $29^2>511$. For $t=8$ the order is $30{,}349{,}316$. The independent [arithmetic check](check.py) finds that $n$ has $5{,}265{,}591$ binary digits. The proof establishes existence without writing out a sign word of this size.

The frequency bound uses additional lengths. It chooses the least $d$ with $k<2^{28d}$, uses $A=Z\,2^{28d}$, and takes a progression with step $29A$ starting from the displayed formula. At the largest available scale with $2N\le X$ the construction gives a finite set $E$ with every $n\in E$ at most $X$ and
$X\le C\lfloor\log_2 X\rfloor\lvert E\rvert$.
The theorem supplies one $C$ and one starting threshold before $X$ is chosen. It gives the lower bound in Theorem 2 of [Paper III](https://github.com/alext512/littlewood-polynomials/blob/5e596aafdd704804634dc0571b813b9e70f7798a/papers/reflection/reflection.md). It does not assert an upper estimate or a density on a single doubling sequence.

## Why an actual sign word exists

The finite obstruction by itself only bounds the order. The proof supplies the missing witness at the same $n,k$ through a finite probability calculation.

1. **Obstruction.** [`Obstruction.upper` and `at_bound`](Obstruction/Bound.lean) apply to ordinary sign words. Each residue sum modulo 29 at the bound is $29^s$ times a normalized entry. For the chosen residue of $n$, the first eighteen entries have values $\pm1$ and the remaining eleven vanish. Of the 48,620 balanced patterns, the successive moment tests leave 1,564, then 44, then four, then none. [The last step](Obstruction/Computation.lean) excludes a higher order. Symmetry also fails directly since nine equal pairs cannot be balanced. [`Obstruction.maximum`](Obstruction/Obstruction.lean) still requires attainment.
2. **Fourier test.** [`Biased.finite_fourier`](Biased/Criterion.lean) proves a positive probability for the exact integer zero event under [a finite list of tests](Biased/Model.lean). The table has entries $i^j$ with $0\le i<n$, $0\le j<k$. The [modulus](Symmetry/Frequency.lean) $F=n^{k+1}$ strictly exceeds every absolute column sum. The sign probabilities at site $i$ are $(1\pm w_i)/2$. The same vector of means is used for every frequency. Large energies contribute a bounded tail. Small energies require a small pointwise residual, a cubic bound and an even phase.
3. **Small residuals.** Write $\Delta_b=X^b-1$ acting by forward shifts. For a low-energy mode the residual $u$ is a polynomial sequence plus an integral correction $g$, with $|u_i|\le1/2$. [The determinant identity](Symmetry/Vandermonde.lean) bounds the operator for $V_m(X^d)=\prod_{0\le i<j<m}\Delta_{d(j-i)}$ by $m!$ in the supremum norm. The [operators](Symmetry/Stencil.lean) are $V_m(X^d)^e\Delta_d^4$ with $(m,e,d)$ equal to $(8192,t/8,1)$, $(512,29t,1)$ and $(29,9344t,L)$. [Sampling both ways](Symmetry/Wide.lean) gives $|u_i|\le 2^{-313000t}$ on the original interval. The second operator gives a recurrence dividing $\Delta_{29L}^k$. [Extension](Symmetry/Extension.lean) preserves the integer correction and the original polynomial.
4. **Periodic reduction.** For the last operator $E$ at step $L$, large strides give $\Delta_{29L}Eu=0$ and $\Delta_{29L}^7\Delta_{29}^k u=0$ on the extension. The [integer difference identity](Symmetry/Power29.lean) $\Delta_L^{29}=\Delta_{29L}+29\Delta_L Q$ forces divisibility by $29^{s-7}$ of $\Delta_{29}^k Eu$. [Periodicity and coprimality](Symmetry/Descent.lean) pass this to $\Delta_{29}Eu$, which is too small to be nonzero. Since $E$ divides $\Delta_Z^k$, [`mode`](Symmetry/Mode.lean) gives $u=a+c$ on the interval, with $\Delta_Z^k a=0$ and $c$ of period 29.
5. **One choice of means and one integer polynomial.** Use the [profile](Symmetry/Pattern.lean) with positive positions $0,1,2,3,6,8,13,14,15$. The [box averages](Symmetry/Box.lean) supply means of absolute value at most $3/4$ annihilating the first component and pairing as $29^s$ times this profile on the second. An [integral lift](Symmetry/CyclicLift.lean), [parity correction](Symmetry/OddLift.lean) and [monic remainder](Symmetry/ShortLift.lean) supply a polynomial $H$ of degree below $n$ with odd coefficients on the interval and exactly the same two pairings. Divisibility by $\Delta_Z^k$ kills the polynomial part of $u$. Thus [`even_phase`](Symmetry/Pairing.lean) proves $\sum_i w_i u_i-\sum_i g_i\in2\mathbb Z$. The degree bound makes the entire pairing valid on the original interval.
6. **Existence, maximum and counts.** [`test` and `has_signs`](Symmetry/Test.lean) prove all tests and use `Biased.support` to obtain a sign word. [`frame_failure`](Symmetry/Conclusion.lean) now applies the obstruction. The witness need not have the same profile as the means. [Reversal and global negation](Symmetry/Orbit.lean) move a witness to any of the four profiles. [The counting proof](Symmetry/ProfileCount.lean) uses these bijections, the Fourier probability bound and the bound $(7/8)^n$ on the probability of one word.

## Separate shorter length and scope

[Explicit.lean](Symmetry/Explicit.lean) treats the 87-digit integer

```
286796029879408133156588396987420710120602205436581193369040039197931714059928993792000
```

Within `Symmetry.Explicit`, the results `period_spec`, `parameters`, `first_length`, `products` and `margins` check the period, least-multiple rule, exponent totals and numerical inequalities with the two supplied norm values. `Explicit.obstruction_at_n` proves the upper bound 1,628, exclusion of the requested reflection at that order, and classification of any witness at that order. `Explicit.means_at_n` supplies bounded real means for each of the four profiles. **Neither evaluation of the two coefficient norms nor a sign witness at this shorter length is certified here.** No result about this integer is needed by `disproof`.

The family gives an unconditional disproof and the lower frequency estimate. The full range of lengths in Paper III Theorem 1, the general realization and entropy asymptotics of Theorem 3 and the other asymptotic claims lie outside this verification.

## Checking the argument

[Audit.lean](Symmetry/Audit.lean) prints the defining predicates, theorem types and named axiom profiles. [Replay.lean](Replay.lean) checks dependency lists including the separation from `Explicit` and rechecks the full logical closure in a fresh Lean kernel environment. The only logical axioms used are `propext`, `Classical.choice` and `Quot.sound`. The Python examples supply independent tests. None of their numerical outputs is a premise of the Lean proof.
