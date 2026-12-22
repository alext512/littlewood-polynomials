# Release notes

## v1.8.0 · Paper IX

[Deciding Littlewood orders through the binary logarithmic range](papers/binary-range/binary-range.pdf) gives a decision rule for all sufficiently large $n$ through order $\lfloor\log_2 n\rfloor$. On the one boundary where the binary condition can leave a question, use an explicit sum or an integer test on one odd cycle. The result covers exact and lower-bound orders and three reflection choices. It resolves the remaining uncertainty in VI on this range. VIII retains its general scope.

The six problems have polynomial-time verification of positive certificates on binary inputs. There is no corresponding search guarantee, effective lower threshold or verdict at length 480 and order 13. The [first edition](papers/binary-range/README.md) includes Markdown, TeX, finite proof calculations and supplementary examples. No Lean verification of IX is claimed. Earlier paper directories are unchanged.

## v1.7.0 · Paper VIII

[Exact arithmetic criteria and verification of Littlewood orders](papers/exact-orders/exact-orders.pdf) gives two exact tests for every length and a recovery result under a bound on uncertainty. For positive Littlewood requests at all orders it proves a verification bound with a fixed power saving over literal words. The tests can require large searches. The paper gives no verdict at length 480 and order 13.

The [paper directory](papers/exact-orders/README.md) contains the first edition, its Markdown and TeX and nine reproducible finite checks. No Lean proof is claimed for this edition. The earlier papers, code and proof records are unchanged.

## v1.6.0 · Paper V, Version 2

[Reflection at the shortest length for Littlewood polynomials](papers/shortest-reflection/shortest-reflection.pdf) adds an integrated [Lean proof](papers/shortest-reflection/lean/Full/README.md) to the results of the [first edition](https://github.com/alext512/littlewood-polynomials/releases/tag/v1.2.0). The mathematical statements are unchanged. The proof covers the doubling example, the ratio $4/3$ when either reflection is allowed and the further conclusions on the profiles and counts.

The [recorded replay](papers/shortest-reflection/lean/Full/replay.txt) checked 43,297 declaration types, including dependencies. See the [proof guide](papers/shortest-reflection/lean/Full/GUIDE.md), [external inputs and credit](papers/shortest-reflection/lean/Full/INPUTS.md) and [reproduction instructions](papers/shortest-reflection/README.md). The two smaller proofs from Version 1 remain available.

## v1.5.0 · Paper VI, Version 2

[An arithmetic test for Littlewood orders](papers/arithmetic-test/arithmetic-test.pdf) adds an integrated [Lean proof](papers/arithmetic-test/lean/Full/README.md) to the results of the [first edition](https://github.com/alext512/littlewood-polynomials/releases/tag/v1.3.0). The mathematical statements are unchanged. The proof covers exact order in each successful class, both reflection rules and the bound on exceptional lengths in each block and through a growing cutoff. It includes the proof of the prime number theorem from [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/tree/426b540a86d5b4a103cec5528e68168ea172da66).

The [recorded replay](papers/arithmetic-test/lean/Full/replay.txt) checked 78,627 declaration types, including dependencies. See the [proof guide](papers/arithmetic-test/lean/Full/GUIDE.md), [external inputs and credit](papers/arithmetic-test/lean/Full/INPUTS.md) and [reproduction instructions](papers/arithmetic-test/README.md). The two smaller proofs from Version 1 remain available.

## v1.4.0 · Paper VII

[Computing individual signs of high-order Littlewood polynomials](papers/individual-signs/individual-signs.pdf) gives a deterministic construction with individual access to coefficients. For lengths meeting explicit divisibility and size conditions, the bit cost of a query including initialization is polynomial in the order and the bit length of the requested length. This complements the arithmetic feasibility test in VI.

The [paper directory](papers/individual-signs/README.md) contains the source, Python implementation, worked examples and partial Lean proofs. Earlier paper directories and Lean projects are unchanged from [v1.3.0](https://github.com/alext512/littlewood-polynomials/tree/v1.3.0).

## v1.3.0 · Paper VI

[An arithmetic test for Littlewood orders](papers/arithmetic-test/arithmetic-test.pdf) appears here in its first edition. For sufficiently large lengths, an outer test is necessary for order at least $k$ and an inner test is sufficient for exact order $k$. The number of lengths through $X$ at which the tests disagree for any order or either choice of whether to require reflection is at most $X^{1/8+o(1)}$.

The [paper directory](papers/arithmetic-test/README.md) contains the source, reproduction instructions and partial Lean proofs. Earlier paper directories and Lean projects are unchanged from [v1.2.0](https://github.com/alext512/littlewood-polynomials/tree/v1.2.0).

## v1.2.0 · Paper V

[Reflection at the shortest length for Littlewood polynomials](papers/shortest-reflection/shortest-reflection.pdf) appears here in its first edition. It proves sharp doubling for prescribed reflection and gives a separate range where even allowing either reflection increases the least length by a factor of $4/3$. The calculation of 31-entry blocks is part of the proof.

The [paper directory](papers/shortest-reflection/README.md) contains the source, reproduction instructions and partial Lean proofs. Earlier paper directories and Lean projects are unchanged from [v1.1.0](https://github.com/alext512/littlewood-polynomials/tree/v1.1.0).

## v1.1.0 · Companion to Paper III

This version adds [Effective counterexamples to symmetry for Littlewood polynomials](papers/companion/counterexample.pdf), its [Markdown](papers/companion/counterexample.md) and [TeX](papers/companion/counterexample.tex), two finite checks and the separate [Lean proof](lean/SymmetryFailure/README.md).

The new paper answers two questions left by the use of an unspecified sufficiently large parameter in Paper III.

1. Can one give a particular length where no maximizer is symmetric? Theorem 1 specifies an 87-digit length and proves the maximum order 1,628, with all four profiles attained. The proof uses two exact norm calculations. Lean verifies several parts at this length. Obtaining the signs still requires the written argument.
2. Can one certify the disproof from the moment equations through existence and counting? Theorem 2 gives a different family that starts at order 30,349,316. The proof in Lean covers the family, including the existence of words, the maximum and failure of reflection under both conventions. Sections 18 and 19 count words and lengths separately. The lower estimate for lengths recovers one direction of Paper III's Theorem 2.

This version does not locate the first failure or provide a practical method for listing individual signs. The companion does not require the general asymptotic realization theorem, the upper bound on the number of lengths or the claims on doubling sequences in Paper III.

All four original paper directories and all four original Lean project directories are byte-identical to [v1.0.0](https://github.com/alext512/littlewood-polynomials/tree/v1.0.0). The collection guides, citation metadata, example results, source generator, verification commands and file index now include the companion. The [license](LICENSE) is unchanged.

## v1.0.0 · Papers I–IV

[Original snapshot](https://github.com/alext512/littlewood-polynomials/tree/5e596aafdd704804634dc0571b813b9e70f7798a) with four papers, the corresponding sources, examples and finite Lean developments.
