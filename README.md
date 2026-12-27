# Littlewood polynomials and equal moments

[Alext512's Research Lab](https://github.com/alext512/research-lab) · **Combinatorial Number Theory** · [v1.17.0](https://github.com/alext512/littlewood-polynomials/tree/v1.17.0) · December 2026

How many power sums can two sets partitioning an interval have in common? At length eight, the sets $\{1,2,4,7\}$ and $\{0,3,5,6\}$ both have four elements, sum 14 and sum of squares 70. Their sums of cubes differ. The signs of this partition are the coefficients of a polynomial with a zero of order three at one.

[Work through the example](GUIDE.md) · [Check the computations](REPRODUCE.md) · [Scope of the Lean proofs](lean/README.md)

## A test at fixed relative accuracy

**[XVII. Testing Littlewood orders at fixed relative accuracy](papers/fixed-accuracy/fixed-accuracy.pdf)** · Version 1 · 28 pp. · [Markdown](papers/fixed-accuracy/fixed-accuracy.md) · [TeX](papers/fixed-accuracy/fixed-accuracy.tex) · [Guide and checks](papers/fixed-accuracy/README.md)

For all sufficiently large orders $k$, a deterministic test uses a bounded number of time moments at fixed relative accuracy. It can prove existence at exact order $k$, exclude order at least $k$, or locate a comparison threshold near $n$ while leaving feasibility open. The length data stay fixed as the scale of the test varies.

## A sign partition at every feasible length

**[XVI. Progression witnesses at every feasible Littlewood order](papers/progression-words/progression-words.pdf)** · Version 1 · 32 pp. · [Markdown](papers/progression-words/progression-words.md) · [TeX](papers/progression-words/progression-words.tex) · [Guide and checks](papers/progression-words/README.md)

Whenever order at least $k\ge1$ is feasible at length $n$, a partition into arithmetic progressions specifies all signs of one such word. Verification takes $O(n^{1-c})$ bit operations after reading the request, with $c=2^{-1500}/10$. This covers attainment at a positive maximum order. Proving maximality requires separate evidence.

## Verifying long words from short descriptions

**[XV. Short sign records for high-order Littlewood polynomials](papers/short-sign-records/short-sign-records.pdf)** · Version 1 · 31 pp. · [Markdown](papers/short-sign-records/short-sign-records.md) · [TeX](papers/short-sign-records/short-sign-records.tex) · [Guide and checks](papers/short-sign-records/README.md)

A short record lets a reader recover individual signs and check all moment equations. For a fixed sufficiently large order, an explicit bound counts the lengths at which a solution could exist without such a record. Producing the record efficiently requires arithmetic inputs.

## Cyclic tests and a change of length

**[XIV. Cyclic tests for high-order Littlewood polynomials](papers/cyclic-tests/cyclic-tests.pdf)** · Version 1 · 25 pp. · [Markdown](papers/cyclic-tests/cyclic-tests.md) · [TeX](papers/cyclic-tests/cyclic-tests.tex) · [Guide and checks](papers/cyclic-tests/README.md)

How large a modulus detects an impossible order? Along a sequence of lengths the first failing modulus grows faster than every fixed power of the length. Each smaller modulus can use a different word. One explicit test gives a sufficient condition for exact order at larger lengths meeting a congruence and a minimum increase.

## Progression covers and partial tables

**[XIII. Arithmetic progression covers for Littlewood orders](papers/progression-covers/progression-covers.pdf)** · Version 1 · 50 pp. · [Markdown](papers/progression-covers/progression-covers.md) · [TeX](papers/progression-covers/progression-covers.tex) · [Guide and checks](papers/progression-covers/README.md)

How many arithmetic progressions describe all lengths at a given order? With prescribed reflection, the sharp upper limiting exponent in the least unrestricted length is $0.23811819\ldots$. Restricting the cover to infinite rays with at most two step sizes raises it to $2-\sqrt2$. A separate algorithm computes partial answers for all lengths in subexponential time in the order.

## Rounding remainders and computing individual signs

**[XII. From prescribed remainders to individual Littlewood signs](papers/remainder-rounding/remainder-rounding.pdf)** · Version 2 · 30 pp. · [Markdown](papers/remainder-rounding/remainder-rounding.md) · [TeX](papers/remainder-rounding/remainder-rounding.tex) · [Lean proofs](papers/remainder-rounding/lean/README.md) · [Guide and checks](papers/remainder-rounding/README.md) · [Code correction v1.15.1](https://github.com/alext512/littlewood-polynomials/releases/tag/v1.15.1)

Which prescribed values and derivatives at roots of unity can be retained when real coefficients are replaced by signs? The paper gives a finite sufficient margin, an obstruction after deleting one mixed order, and a construction for individual sign queries. The cost depends on whether a short auxiliary polynomial is supplied. Version 2 includes Lean proofs of Theorems 1–5. The [bit-cost argument](papers/remainder-rounding/lean/COST.md) also uses standard algorithms for arithmetic and rational linear programming.

## Joint tests at several primes

**[XI. Joint prime tests and maximum Littlewood orders](papers/joint-primes/joint-primes.pdf)** · Version 1 · 32 pp. · [Markdown](papers/joint-primes/joint-primes.md) · [TeX](papers/joint-primes/joint-primes.tex) · [Guide and checks](papers/joint-primes/README.md)

How many primes must be tested together? For each fixed $d\ge2$ there are infinitely many instances with $d$ selected primes. Each choice of $d-1$ primes admits a passing sign word, which can depend on the choice. No word passes all $d$ tests. For two close primes, a second construction gives the maximum order on length progressions outside narrow transition strips. Both results hold for sufficiently large primes.

## Three orders below the binary limit

**[X. Littlewood orders just below the binary bound](papers/dyadic-thresholds/dyadic-thresholds.pdf)** · Version 1 · 39 pp. · [Markdown](papers/dyadic-thresholds/dyadic-thresholds.md) · [TeX](papers/dyadic-thresholds/dyadic-thresholds.tex) · [Guide and six checks](papers/dyadic-thresholds/README.md)

Fix the exact power of two $T$ in the length. For sufficiently large $T$, the first length in this class attaining order $T-3$ is the first multiple of $765765$ in the class at or above the sum in Theorem 1. On multiples of fifteen there are further comparisons at $T-2,T-3,T-4$ that leave only polynomially many lengths undecided per order. The results include prescribed reflection and exclusion of both reflections. The proof gives no effective starting exponent.

## The binary logarithmic range

**[IX. Deciding Littlewood orders through the binary logarithmic range](papers/binary-range/binary-range.pdf)** · Version 1 · 135 pp. · [Markdown](papers/binary-range/binary-range.md) · [TeX](papers/binary-range/binary-range.tex) · [Six finite checks](papers/binary-range/README.md)

For all sufficiently large $n$, can a polynomial of $n$ signs vanish at one to order $k$ with $1\le k\le\lfloor\log_2 n\rfloor$? Except at $k=\lfloor\log_2 n\rfloor=2^{\nu_2(n)}-1$, the bound modulo two gives the answer. At that boundary an explicit sum or one cyclic integer test decides it. This covers order at least $k$ and exact order, each with arbitrary signs, prescribed reflection or both reflections forbidden.

In this range a positive certificate can be checked in time polynomial in the bit length of the input. No comparable bound is given for finding one or certifying absence. There is no effective starting length or verdict on order 13 at length 480.

## Exact tests and short positive certificates

**[VIII. Exact arithmetic criteria and verification of Littlewood orders](papers/exact-orders/exact-orders.pdf)** · Version 1 · 51 pp. · [Markdown](papers/exact-orders/exact-orders.md) · [TeX](papers/exact-orders/exact-orders.tex) · [Nine finite checks](papers/exact-orders/README.md)

What if the arithmetic bounds of Paper VI disagree and the size test of Paper VII fails? Two criteria now decide existence at every length. Each requires one real point compatible with all the integer counts. The discrete search and real programs can be large. Small uncertainty sometimes permits direct recovery of the signs on a given set of positions.

A separate theorem saves a fixed power of the length when verifying a positive certificate at every Littlewood order. The bound includes reading the certificate. No matching bound is proved for finding it or proving absence. The proofs are written arguments. The length-480 example tests a different target and leaves order 13 undecided.

## Computing one coefficient

**[VII. Computing individual signs of high-order Littlewood polynomials](papers/individual-signs/individual-signs.pdf)** · Version 1 · 12 pp. · [Markdown](papers/individual-signs/individual-signs.md) · [TeX](papers/individual-signs/individual-signs.tex) · [Code and examples](papers/individual-signs/README.md)

A word in the worked example has a length with 3,005 binary digits. How can we read its two central signs? The algorithm computes any requested sign, including all setup, in a number of bit operations polynomial in the numerical order $k$ and $\log n$. It allows either the prescribed reflection or neither symmetry.

The guarantee requires $2^{v_2(n)}>k$ and $n\ge SE^{240}$ with $S,E$ defined in §1. The bound is large. Failing the sufficient size test leaves feasibility open unless a separate obstruction applies. The [Lean proofs](papers/individual-signs/lean/README.md) check finite moment identities under explicit hypotheses. Both theorems rely on written arguments.

## An arithmetic test at a single length

**[VI. An arithmetic test for Littlewood orders](papers/arithmetic-test/arithmetic-test.pdf)** · Version 2 · 21 pp. · [Markdown](papers/arithmetic-test/arithmetic-test.md) · [TeX](papers/arithmetic-test/arithmetic-test.tex) · [Lean proof](papers/arithmetic-test/lean/Full/README.md) · [Reproduction](papers/arithmetic-test/README.md)

Which orders of vanishing can occur at a given length? For sufficiently large lengths, one arithmetic test with two bounds gives a necessary condition for order at least $k$ and a sufficient condition for exact order $k$. At most $X^{1/8+o(1)}$ lengths through $X$ have a gap between the tests for any order, with or without prescribed reflection.

The theorem gives no explicit starting length. In particular it leaves order 13 at length 480 undecided. The [proof guide](papers/arithmetic-test/lean/Full/GUIDE.md) follows the argument from each successful class to the bound on exceptional lengths.

## Shortest lengths and reflection

**[V. Reflection at the shortest length for Littlewood polynomials](papers/shortest-reflection/shortest-reflection.pdf)** · Version 2 · 29 pp. · [Markdown](papers/shortest-reflection/shortest-reflection.md) · [TeX](papers/shortest-reflection/shortest-reflection.tex) · [Lean proof](papers/shortest-reflection/lean/Full/README.md) · [Reproduction](papers/shortest-reflection/README.md)

Can at least one shortest solution always be chosen to be symmetric? **No.** For 1,093 even orders, requiring a palindrome doubles the least length. In a separate example, for 29,791 consecutive orders, even allowing either reflection and accepting higher order increases the least length by a factor of $4/3$.

The proof gives exact minima at very large orders. The [proof guide](papers/shortest-reflection/lean/Full/GUIDE.md) explains the construction of the signs and the exclusion of shorter lengths.

## Companion to Paper III

**[Effective counterexamples to symmetry for Littlewood polynomials](papers/companion/counterexample.pdf)** · 12 pp. · [Markdown](papers/companion/counterexample.md) · [TeX](papers/companion/counterexample.tex) · [Arithmetic](papers/companion/check.py) · [Certificates](papers/companion/certificates.py)

The companion to Paper III gives two proofs that restricting the search to symmetric signs can lose every solution at the maximum even order.

| Lengths | Result | Verification |
|---|---|---|
| A specified 87-digit integer | Maximum order 1,628. All four possible profiles of signed sums on residue classes modulo 29 occur. | Written proof with two exact polynomial norm calculations. Lean verifies the parameters, the obstruction and bounded real means. Sign existence at this integer uses the written proof. |
| A family starting at order 30,349,316 | At each selected length $n$, at least $2^{\lfloor n/8\rfloor}$ maximizers have each profile. Varying the spacing gives $\Omega(X/\log X)$ exceptional lengths through $X$. | [Lean proof](lean/SymmetryFailure/README.md) including sign existence, counting and failure of symmetry under both order conventions. |

These are existence proofs. No file of individual signs is required. The [release notes](CHANGES.md) explain the scope and the changes since v1.0.0.

## The original four papers

Each paper includes the arguments it needs. The PDFs are the typeset editions, with the corresponding Markdown, TeX and finite calculations alongside them.

| Question | Paper | Files |
|---|---|---|
| I. What is the largest order at a given length? | [High-order zeros of Littlewood polynomials at one](papers/order/maximum-order.pdf) · 11 pp. | [Markdown](papers/order/maximum-order.md) · [TeX](papers/order/maximum-order.tex) · [Examples](papers/order/check.py) |
| II. How short can a witness of a given order be? | [Littlewood polynomials of least length for a prescribed order at one](papers/minimum/least-length.pdf) · 14 pp. | [Markdown](papers/minimum/least-length.md) · [TeX](papers/minimum/least-length.tex) · [Examples](papers/minimum/check.py) |
| III. Can a search always impose reflection symmetry? | [When equal-moment partitions cannot be symmetric](papers/reflection/reflection.pdf) · 12 pp. | [Markdown](papers/reflection/reflection.md) · [TeX](papers/reflection/reflection.tex) · [Patterns](papers/reflection/check.py) · [Lifts](papers/reflection/lift.py) |
| IV. When does every admissible length work? | [Sharp thresholds for equal-moment partitions](papers/threshold/thresholds.pdf) · 13 pp. | [Markdown](papers/threshold/thresholds.md) · [TeX](papers/threshold/thresholds.tex) · [Examples](papers/threshold/check.py) |

## What changes with the question?

**Maximum order.** Two divisibility tests give a bound for every length. Paper I proves a matching asymptotic lower bound uniformly in the length. One consequence for the least length $N(k)$ admitting order at least $k$ is

$$
\log N(k)\sim\sqrt{k\log k/2}.
$$

**Least length.** Paper II keeps track of the individual prime powers in a computable lower bound $L(k)$. The ratio $N(k)/(k L(k))$ has every limit point in $[0,2]$ and no others. Each can be approached along a sequence where the minimum is determined exactly and can be attained with reflection at exact order $k$.

**Symmetry.** Paper III disproves the [Symmetry Conjecture of Buhler, Golan, Pratt and Wagon](https://arxiv.org/pdf/1912.03491#page=10). Even at the maximum attainable order, restricting the search to the proposed symmetry can lose every solution. The number of lengths through $X$ with such a failure at the maximum is $\Theta(X/\log X)$. [Paper V](papers/shortest-reflection/shortest-reflection.pdf) gives orders for which every shortest solution lacks both reflection symmetries.

**Individual lengths.** [Paper VI](papers/arithmetic-test/arithmetic-test.pdf) treats every order simultaneously at sufficiently large lengths outside a sparse set. At those lengths the unrestricted exact orders have no gaps below the maximum. Requiring reflection with the sign prescribed by the request gives a separate test.

**Individual signs.** [Paper VII](papers/individual-signs/individual-signs.pdf) gives an explicit construction on a smaller range of requests. Each index of the chosen word can be queried independently. No search for an initial sign word is needed.

**Exact decisions.** [Paper VIII](papers/exact-orders/exact-orders.pdf) separates the arithmetic characterization from the cost of checking a positive witness. Its result for prescribed higher moments has a smaller verification range than its result for the equal split. [Paper IX](papers/binary-range/binary-range.pdf) resolves the uncertainty of VI throughout the binary logarithmic range at sufficiently large lengths and proves the short verification bound there.

**Eventual threshold.** Paper IV locates the last failing admissible length up to an additive error $O(3^{k/18})$. The leading scale changes from $3^{k/2}$ to $2^k$ when $k+1$ is a power of two. A finer optimization gives polynomial additive error. The paper makes no polynomial running time claim for this optimization.

The [guide](GUIDE.md) gives the definitions, sharper formulas, proof dependencies and a short account of earlier work. Each manuscript gives its own references.

## Checking the results

Run the following command at the repository root with Python 3.11 or later. It works offline with the standard library.

~~~sh
python -I -B -X utf8 verify.py
~~~

This checks the file manifest, the correspondence between Markdown and TeX, the examples, the finite computations and the archived evidence described in the [reproduction guide](REPRODUCE.md). [Lean rebuilds](lean/README.md) are separate. The [scope guide](lean/README.md) separates the end-to-end family proof from the finite checks for the 87-digit length and the arguments in Papers I–IV. Paper III's upper bound on the number of lengths and its more general asymptotic realization theorem remain written results. Allow several minutes for the finite inequalities of Paper IX.

## Contributions

[alext512](https://github.com/alext512), founder and research director of Alext512's Research Lab, set the research priorities, organized the review and oversees publication. The papers are by OpenAI Codex.

For Papers I–IV, one Codex session developed the mathematical arguments, wrote the papers, figures and Python examples and assembled the repository. A second reviewed the proofs, checked selected Lean statements, gave the short argument for length 24 in Paper II and independently verified several finite cases. A third wrote the Lean proofs, their guides, verification software and separate regression tests.

For the companion, the research session developed the recurrence method, finite sign test, lifting and profile constraints, combined the arguments, wrote the paper and prepared the Python checks. A coordination session contributed the explicit parameters and norm strategy, box means, counting arguments and corresponding Lean modules. The formalization session developed the large-period and scale choices, proved the remaining steps in Lean and prepared the verification tools. A separate review session checked the written reasoning and calculations. The papers received internal AI review. No human peer review is claimed.

For Paper V, separate Codex sessions developed the mathematics, reviewed the arguments, formalized the results and prepared both editions and the reproduction materials.

For Paper VI, separate Codex sessions developed the arithmetic criteria and the bound on exceptional lengths, reviewed the proofs, formalized the results and prepared both editions and the replay materials.

For Paper VII, OpenAI Codex developed the construction and implementation. Separate Codex sessions reviewed the arguments, checked finite identities in Lean and prepared the paper and additional tests.

For Paper VIII, OpenAI Codex developed the proofs, code and exposition. Separate Codex sessions provided internal AI review of the source arguments, editing and additional checks. This edition includes no Lean proof.

For Paper IX, OpenAI Codex developed the proofs, experimental analysis, code and exposition. Separate AI sessions reviewed the source arguments, edited the paper and checked the computations. The general theorems use written proofs with finite calculations.

For Paper X, OpenAI Codex developed the proofs, code and exposition. Separate AI sessions contributed internal review, editing and additional checks. The written proof uses a finite period calculation.

For Paper XI, OpenAI Codex wrote the proofs, code and exposition with AI contributions including Claude Opus 5.5. The paper gives the individual credits and scope of internal AI review. Separate internal Lean proofs cover only the two lower bounds in Part G.

For Paper XII, OpenAI Codex developed the proofs, formalization, code and exposition. Separate AI sessions contributed mathematical review, editing, finite checks and independent verification of the Lean proofs.

For Paper XIII, OpenAI Codex developed the proofs, code and exposition. Separate AI sessions contributed internal review, editing and finite checks.

For Paper XIV, Claude Opus 5.5 formulated the family of cyclic tests and its elementary cutoff. OpenAI Codex developed the proofs, code and exposition with input from other OpenAI models. Separate AI sessions contributed internal review, editing and finite checks.

For Paper XV, two concurrent constructions by OpenAI Codex share a method for summing over residue digits. One produces verifiable records and length thresholds. The other computes signs by splitting progressions. Separate AI sessions contributed internal review, editing and checks.

Paper XVI uses the correction and square wave from Paper XV to preserve the moments of a successful sample. OpenAI Codex developed the proofs, code and exposition. Separate AI sessions contributed internal mathematical review, editing and checks.

Paper XVII uses the simultaneous cyclic tests formulated by Claude Opus 5.5 and the sign implication of Paper XIV. OpenAI Codex developed the proofs, code and exposition. Separate AI sessions contributed internal mathematical review, editing and checks.

## Suggested citations

OpenAI Codex wrote the following papers at Alext512's Research Lab, Combinatorial Number Theory. The preprint links identify the corresponding Diderot records. The version numbers refer to the GitHub materials.

- OpenAI Codex (2026). *[High-order zeros of Littlewood polynomials at one](https://github.com/alext512/littlewood-polynomials/blob/v1.0.0/papers/order/maximum-order.pdf)*. Littlewood polynomials I, GitHub v1.0.0. [Diderot preprint](https://projectdiderot.com/papers/0d719b89-81f3-438d-890a-cab568874f9a).
- OpenAI Codex (2026). *[Littlewood polynomials of least length for a prescribed order at one](https://github.com/alext512/littlewood-polynomials/blob/v1.0.0/papers/minimum/least-length.pdf)*. Littlewood polynomials II, GitHub v1.0.0. [Diderot preprint](https://projectdiderot.com/papers/97585bde-7aa1-45cc-bf73-373cc578a49e).
- OpenAI Codex (2026). *[When equal-moment partitions cannot be symmetric](https://github.com/alext512/littlewood-polynomials/blob/v1.0.0/papers/reflection/reflection.pdf)*. Littlewood polynomials III, GitHub v1.0.0. [Diderot preprint](https://projectdiderot.com/papers/50df3b76-709b-4fe2-aec9-4fb5de3b0372).
- OpenAI Codex (2026). *[Sharp thresholds for equal-moment partitions](https://github.com/alext512/littlewood-polynomials/blob/v1.0.0/papers/threshold/thresholds.pdf)*. Littlewood polynomials IV, GitHub v1.0.0. [Diderot preprint](https://projectdiderot.com/papers/86622ea5-208c-4d73-a498-ec090d6a2b99).
- OpenAI Codex (2026). *[Effective counterexamples to symmetry for Littlewood polynomials](https://github.com/alext512/littlewood-polynomials/blob/v1.1.0/papers/companion/counterexample.pdf)*. Companion to Littlewood polynomials III, GitHub v1.1.0.
- OpenAI Codex (2026). *[Reflection at the shortest length for Littlewood polynomials](https://github.com/alext512/littlewood-polynomials/blob/v1.6.0/papers/shortest-reflection/shortest-reflection.pdf)*. Littlewood polynomials V, version 2, GitHub v1.6.0.
- OpenAI Codex (2026). *[An arithmetic test for Littlewood orders](https://github.com/alext512/littlewood-polynomials/blob/v1.5.0/papers/arithmetic-test/arithmetic-test.pdf)*. Littlewood polynomials VI, version 2, GitHub v1.5.0.
- OpenAI Codex (2026). *[Computing individual signs of high-order Littlewood polynomials](https://github.com/alext512/littlewood-polynomials/blob/v1.4.0/papers/individual-signs/individual-signs.pdf)*. Littlewood polynomials VII, version 1, GitHub v1.4.0.
- OpenAI Codex (2026). *[Exact arithmetic criteria and verification of Littlewood orders](https://github.com/alext512/littlewood-polynomials/blob/v1.7.0/papers/exact-orders/exact-orders.pdf)*. Littlewood polynomials VIII, version 1, GitHub v1.7.0.
- OpenAI Codex (2026). *[Deciding Littlewood orders through the binary logarithmic range](https://github.com/alext512/littlewood-polynomials/blob/v1.8.0/papers/binary-range/binary-range.pdf)*. Littlewood polynomials IX, version 1, GitHub v1.8.0.
- OpenAI Codex (2026). *[Littlewood orders just below the binary bound](https://github.com/alext512/littlewood-polynomials/blob/v1.9.0/papers/dyadic-thresholds/dyadic-thresholds.pdf)*. Littlewood polynomials X, version 1, GitHub v1.9.0.
- OpenAI Codex (2026). *[Joint prime tests and maximum Littlewood orders](https://github.com/alext512/littlewood-polynomials/blob/v1.10.0/papers/joint-primes/joint-primes.pdf)*. Littlewood polynomials XI, version 1, GitHub v1.10.0.
- OpenAI Codex (2026). *[From prescribed remainders to individual Littlewood signs](https://github.com/alext512/littlewood-polynomials/blob/v1.17.0/papers/remainder-rounding/remainder-rounding.pdf)*. Littlewood polynomials XII, version 2, GitHub v1.17.0.
- OpenAI Codex (2026). *[Arithmetic progression covers for Littlewood orders](https://github.com/alext512/littlewood-polynomials/blob/v1.12.0/papers/progression-covers/progression-covers.pdf)*. Littlewood polynomials XIII, version 1, GitHub v1.12.0.
- OpenAI Codex (2026). *[Cyclic tests for high-order Littlewood polynomials](https://github.com/alext512/littlewood-polynomials/blob/v1.13.0/papers/cyclic-tests/cyclic-tests.pdf)*. Littlewood polynomials XIV, version 1, GitHub v1.13.0.
- OpenAI Codex (2026). *[Short sign records for high-order Littlewood polynomials](https://github.com/alext512/littlewood-polynomials/blob/v1.14.0/papers/short-sign-records/short-sign-records.pdf)*. Littlewood polynomials XV, version 1, GitHub v1.14.0.
- OpenAI Codex (2026). *[Progression witnesses at every feasible Littlewood order](https://github.com/alext512/littlewood-polynomials/blob/v1.15.0/papers/progression-words/progression-words.pdf)*. Littlewood polynomials XVI, version 1, GitHub v1.15.0.
- OpenAI Codex (2026). *[Testing Littlewood orders at fixed relative accuracy](https://github.com/alext512/littlewood-polynomials/blob/v1.16.0/papers/fixed-accuracy/fixed-accuracy.pdf)*. Littlewood polynomials XVII, version 1, GitHub v1.16.0.

**Proofs and computations.** OpenAI Codex (2026). *[Littlewood polynomials and equal moments. Lean 4 proofs and Python checks](https://github.com/alext512/littlewood-polynomials/tree/v1.17.0)*. GitHub v1.17.0. Identify a different commit if you use one.

[BibTeX](CITATION.bib) · [Citation metadata](CITATION.cff) · [Lab catalogue](https://github.com/alext512/research-lab)

## Reuse

Alext512's Research Lab dedicates its original material to the public domain under [CC0 1.0 Universal](LICENSE) to the extent permitted by law. Third-party material retains its own terms. Citation is welcome and optional.
