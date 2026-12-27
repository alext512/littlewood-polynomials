# Release notes

## v1.17.0 · Paper XII, Version 2

[From prescribed remainders to individual Littlewood signs](https://github.com/alext512/littlewood-polynomials/blob/v1.17.0/papers/remainder-rounding/remainder-rounding.pdf) adds [Lean proofs](papers/remainder-rounding/lean/GUIDE.md) of Theorems 1–5, a [rebuild with two kernel replays](papers/remainder-rounding/lean/README.md) and a [guide to the bit costs](papers/remainder-rounding/lean/COST.md). The mathematical statements and proofs in Parts A–E are unchanged. The five finite checks include the [v1.15.1 correction](https://github.com/alext512/littlewood-polynomials/releases/tag/v1.15.1).

## v1.16.0 · Paper XVII

[Testing Littlewood orders at fixed relative accuracy](https://github.com/alext512/littlewood-polynomials/blob/v1.16.0/papers/fixed-accuracy/fixed-accuracy.pdf) bounds the number of time moments and the cost of testing one length and order at fixed relative accuracy. An unresolved answer locates a threshold of the comparison and can leave the sign question open. The [standalone package](papers/fixed-accuracy/README.md) includes written proofs and five reproducible computations.

## v1.15.1 · Paper XII, Part C §6

The [Part C §6 check](papers/remainder-rounding/checks/reserve.py) now counts 2 per exterior `+--+` block in the second Taylor coefficient before flips. The previous code counted 1. Direct sums over the sites test the corrected formula. All 48 words have exact order two as reported. The [paper](https://github.com/alext512/littlewood-polynomials/blob/v1.11.0/papers/remainder-rounding/remainder-rounding.pdf) is unchanged.

## v1.15.0 · Paper XVI

[Progression witnesses at every feasible Littlewood order](https://github.com/alext512/littlewood-polynomials/blob/v1.15.0/papers/progression-words/progression-words.pdf) shows that whenever a positive order is attainable at a given length, some word attaining it has a directly verifiable partition specifying all its signs. The [standalone package](papers/progression-words/README.md) includes written proofs and five reproducible computations.

## v1.14.0 · Paper XV

[Short sign records for high-order Littlewood polynomials](https://github.com/alext512/littlewood-polynomials/blob/v1.14.0/papers/short-sign-records/short-sign-records.pdf) gives a way to verify a sign word from a short description and bounds the number of lengths where such a description might be missing. The [standalone package](papers/short-sign-records/README.md) includes written proofs and seven reproducible computations.

## v1.13.0 · Paper XIV

[Cyclic tests for high-order Littlewood polynomials](https://github.com/alext512/littlewood-polynomials/blob/v1.13.0/papers/cyclic-tests/cyclic-tests.pdf) determines the first failing cyclic modulus on a sequence of lengths and proves a sufficient condition after increasing the length along a progression. The [standalone package](papers/cyclic-tests/README.md) includes written proofs and four reproducible computations.

## v1.12.0 · Paper XIII

[Arithmetic progression covers for Littlewood orders](https://github.com/alext512/littlewood-polynomials/blob/v1.12.0/papers/progression-covers/progression-covers.pdf) bounds the number of arithmetic progressions describing the true length sets and gives algorithms for partial tables. Under prescribed reflection the upper limiting exponents are sharp at a single order and through a length cutoff. The [standalone package](papers/progression-covers/README.md) includes written proofs and nine reproducible computations.

## v1.11.0 · Paper XII

[From prescribed remainders to individual Littlewood signs](https://github.com/alext512/littlewood-polynomials/blob/v1.11.0/papers/remainder-rounding/remainder-rounding.pdf) gives a finite sign test for a new list of remainders, shows how one missing mixed order can obstruct a prescribed class and separates two costs in the sufficient length for individual sign queries. The [standalone package](https://github.com/alext512/littlewood-polynomials/tree/v1.11.0/papers/remainder-rounding) includes written proofs and five reproducible computations.

## v1.10.0 · Paper XI

[Joint prime tests and maximum Littlewood orders](https://github.com/alext512/littlewood-polynomials/blob/v1.10.0/papers/joint-primes/joint-primes.pdf) gives a product criterion for simultaneous cyclic tests and maximum orders on calibrated progressions for two primes. The latter rule has at most $O(P)$ individual exceptions in the range of Theorem 5, where $P$ is the smaller prime. The [standalone package](papers/joint-primes/README.md) includes written proofs and six reproducible computations.

## v1.9.0 · Paper X

[Littlewood orders just below the binary bound](https://github.com/alext512/littlewood-polynomials/blob/v1.9.0/papers/dyadic-thresholds/dyadic-thresholds.pdf) gives the first length at order $T-3$ within a class of fixed, sufficiently large exact dyadic part $T$. At $T-2$ and $T-4$, on multiples of fifteen, the polynomial-time comparison in the order leaves a polynomial number of lengths undecided. The [standalone package](papers/dyadic-thresholds/README.md) includes written proofs and six reproducible computations.

## v1.8.1 · Papers I–IX and the companion to III

The [guide](GUIDE.md) connects each result to its hypotheses and proof. [Paper VIII](papers/exact-orders/README.md) separates the exact decision tests from the certificate bounds. [Paper IX](papers/binary-range/README.md) maps the decision rule, shorter tests and verification theorem to the proof pages. The [reproduction instructions](REPRODUCE.md) cover the ten PDFs, finite checks and saved proof records.

The [BibTeX](CITATION.bib) and [CFF](CITATION.cff) records give the current GitHub text and the preceding tag for each edition. The entries below link to the files at the time of each release.

## v1.8.0 · Paper IX

[Deciding Littlewood orders through the binary logarithmic range](https://github.com/alext512/littlewood-polynomials/blob/v1.8.0/papers/binary-range/binary-range.pdf) gives a decision rule for all sufficiently large $n$ through order $\lfloor\log_2 n\rfloor$. On the one boundary where the binary condition can leave a question, use an explicit sum or an integer test on one odd cycle. The result covers exact and lower-bound orders and three reflection choices. It resolves the remaining uncertainty in VI on this range. VIII retains its general scope.

The six problems have polynomial-time verification of positive certificates on binary inputs. The proof gives no corresponding search guarantee or effective starting length. The [first edition](https://github.com/alext512/littlewood-polynomials/blob/v1.8.0/papers/binary-range/README.md) includes Markdown, TeX, finite proof calculations and supplementary examples. No Lean verification of IX is claimed. Earlier paper directories are unchanged.

## v1.7.0 · Paper VIII

[Exact arithmetic criteria and verification of Littlewood orders](https://github.com/alext512/littlewood-polynomials/blob/v1.7.0/papers/exact-orders/exact-orders.pdf) gives two exact tests for every length and a recovery result under a bound on uncertainty. For positive Littlewood requests at all orders it proves a verification bound with a fixed power saving over literal words. The tests can require large searches.

The [paper directory](https://github.com/alext512/littlewood-polynomials/blob/v1.7.0/papers/exact-orders/README.md) contains the first edition, its Markdown and TeX and nine reproducible finite checks. No Lean proof is claimed for this edition. The earlier papers, code and proof records are unchanged.

## v1.6.0 · Paper V, Version 2

[Reflection at the shortest length for Littlewood polynomials](https://github.com/alext512/littlewood-polynomials/blob/v1.6.0/papers/shortest-reflection/shortest-reflection.pdf) adds an integrated [Lean proof](https://github.com/alext512/littlewood-polynomials/blob/v1.6.0/papers/shortest-reflection/lean/Full/README.md) to the results of the [first edition](https://github.com/alext512/littlewood-polynomials/releases/tag/v1.2.0). The mathematical statements are unchanged. The proof covers the doubling example, the ratio $4/3$ when either reflection is allowed and the further conclusions on the profiles and counts.

The [recorded replay](https://github.com/alext512/littlewood-polynomials/blob/v1.6.0/papers/shortest-reflection/lean/Full/replay.txt) checked 43,297 declaration types, including dependencies. See the [proof guide](https://github.com/alext512/littlewood-polynomials/blob/v1.6.0/papers/shortest-reflection/lean/Full/GUIDE.md), [external inputs and credit](https://github.com/alext512/littlewood-polynomials/blob/v1.6.0/papers/shortest-reflection/lean/Full/INPUTS.md) and [reproduction instructions](https://github.com/alext512/littlewood-polynomials/blob/v1.6.0/papers/shortest-reflection/README.md). The two smaller proofs from Version 1 remain available.

## v1.5.0 · Paper VI, Version 2

[An arithmetic test for Littlewood orders](https://github.com/alext512/littlewood-polynomials/blob/v1.5.0/papers/arithmetic-test/arithmetic-test.pdf) adds an integrated [Lean proof](https://github.com/alext512/littlewood-polynomials/blob/v1.5.0/papers/arithmetic-test/lean/Full/README.md) to the results of the [first edition](https://github.com/alext512/littlewood-polynomials/releases/tag/v1.3.0). The mathematical statements are unchanged. The proof covers exact order in each successful class, both reflection rules and the bound on exceptional lengths in each block and through a growing cutoff. It includes the proof of the prime number theorem from [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/tree/426b540a86d5b4a103cec5528e68168ea172da66).

The [recorded replay](https://github.com/alext512/littlewood-polynomials/blob/v1.5.0/papers/arithmetic-test/lean/Full/replay.txt) checked 78,627 declaration types, including dependencies. See the [proof guide](https://github.com/alext512/littlewood-polynomials/blob/v1.5.0/papers/arithmetic-test/lean/Full/GUIDE.md), [external inputs and credit](https://github.com/alext512/littlewood-polynomials/blob/v1.5.0/papers/arithmetic-test/lean/Full/INPUTS.md) and [reproduction instructions](https://github.com/alext512/littlewood-polynomials/blob/v1.5.0/papers/arithmetic-test/README.md). The two smaller proofs from Version 1 remain available.

## v1.4.0 · Paper VII

[Computing individual signs of high-order Littlewood polynomials](https://github.com/alext512/littlewood-polynomials/blob/v1.4.0/papers/individual-signs/individual-signs.pdf) gives a deterministic construction with individual access to coefficients. For lengths meeting explicit divisibility and size conditions, the bit cost of a query including initialization is polynomial in the order and the bit length of the requested length. This complements the arithmetic feasibility test in VI.

The [paper directory](https://github.com/alext512/littlewood-polynomials/blob/v1.4.0/papers/individual-signs/README.md) contains the source, Python implementation, worked examples and partial Lean proofs. Earlier paper directories and Lean projects are unchanged from [v1.3.0](https://github.com/alext512/littlewood-polynomials/tree/v1.3.0).

## v1.3.0 · Paper VI

[An arithmetic test for Littlewood orders](https://github.com/alext512/littlewood-polynomials/blob/v1.3.0/papers/arithmetic-test/arithmetic-test.pdf) appears here in its first edition. For sufficiently large lengths, an outer test is necessary for order at least $k$ and an inner test is sufficient for exact order $k$. The number of lengths through $X$ at which the tests disagree for any order or either choice of whether to require reflection is at most $X^{1/8+o(1)}$.

The [paper directory](https://github.com/alext512/littlewood-polynomials/blob/v1.3.0/papers/arithmetic-test/README.md) contains the source, reproduction instructions and partial Lean proofs. Earlier paper directories and Lean projects are unchanged from [v1.2.0](https://github.com/alext512/littlewood-polynomials/tree/v1.2.0).

## v1.2.0 · Paper V

[Reflection at the shortest length for Littlewood polynomials](https://github.com/alext512/littlewood-polynomials/blob/v1.2.0/papers/shortest-reflection/shortest-reflection.pdf) appears here in its first edition. It proves sharp doubling for prescribed reflection and gives a separate range where even allowing either reflection increases the least length by a factor of $4/3$. The calculation of 31-entry blocks is part of the proof.

The [paper directory](https://github.com/alext512/littlewood-polynomials/blob/v1.2.0/papers/shortest-reflection/README.md) contains the source, reproduction instructions and partial Lean proofs. Earlier paper directories and Lean projects are unchanged from [v1.1.0](https://github.com/alext512/littlewood-polynomials/tree/v1.1.0).

## v1.1.0 · Companion to Paper III

This version adds [Effective counterexamples to symmetry for Littlewood polynomials](https://github.com/alext512/littlewood-polynomials/blob/v1.1.0/papers/companion/counterexample.pdf), its [Markdown](https://github.com/alext512/littlewood-polynomials/blob/v1.1.0/papers/companion/counterexample.md) and [TeX](https://github.com/alext512/littlewood-polynomials/blob/v1.1.0/papers/companion/counterexample.tex), two finite checks and the separate [Lean proof](https://github.com/alext512/littlewood-polynomials/blob/v1.1.0/lean/SymmetryFailure/README.md).

The new paper answers two questions left by the use of an unspecified sufficiently large parameter in Paper III.

1. Can one give a particular length where no maximizer is symmetric? Theorem 1 specifies an 87-digit length and proves the maximum order 1,628, with all four profiles attained. The proof uses two exact norm calculations. Lean verifies several parts at this length. Obtaining the signs still requires the written argument.
2. Can one certify the disproof from the moment equations through existence and counting? Theorem 2 gives a different family that starts at order 30,349,316. The proof in Lean covers the family, including the existence of words, the maximum and failure of reflection under both conventions. Sections 18 and 19 count words and lengths separately. The lower estimate for lengths recovers one direction of Paper III's Theorem 2.

This version does not locate the first failure or provide a practical method for listing individual signs. The companion does not require the general asymptotic realization theorem, the upper bound on the number of lengths or the claims on doubling sequences in Paper III.

All four original paper directories and all four original Lean project directories are byte-identical to [v1.0.0](https://github.com/alext512/littlewood-polynomials/tree/v1.0.0). The collection guides, citation metadata, example results, source generator, verification commands and file index now include the companion. The [license](https://github.com/alext512/littlewood-polynomials/blob/v1.1.0/LICENSE) is unchanged.

## v1.0.0 · Papers I–IV

[Original snapshot](https://github.com/alext512/littlewood-polynomials/tree/5e596aafdd704804634dc0571b813b9e70f7798a) with four papers, the corresponding sources, examples and finite Lean developments.
