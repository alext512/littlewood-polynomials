# Lean companions

[Back to the papers](../README.md) · [Reproduction guide](../REPRODUCE.md)

The companions prove particular statements used in the papers. Each of the five projects in this directory has its own source inventory, pinned toolchain, build instructions, saved transcripts and independent examples. Later papers keep their Lean proofs in their own paper directories. The project for the [companion to Paper III](#iii-companion-a-formal-disproof) proves a family of counterexamples end to end and the lower bound on the number of lengths. It also checks parts of a smaller numerical example.

## XII. From prescribed remainders to individual Littlewood signs

The [proof guide](../papers/remainder-rounding/lean/GUIDE.md) matches Theorems 1–5 to the Lean statements. Parts A–B concern a common remainder and the obstruction when a mixed order is omitted. Parts C–E construct the signs and prove bounds on the data, operations and solver requests. The [bit-cost argument](../papers/remainder-rounding/lean/COST.md) also uses deterministic polynomial-time rational feasibility and integer determinants, with tables shared within a query.

The [rebuild](../papers/remainder-rounding/lean/README.md) compiles shared modules once, then checks each proof separately by kernel replay and transitive axiom analysis. The [input list and credits](../papers/remainder-rounding/lean/INPUTS.md) identify the sources shared with Paper VI.

## IX. Deciding Littlewood orders through the binary logarithmic range

Paper IX uses written proofs with [finite computations](../papers/binary-range/README.md) in Parts P and R. It invokes a theorem from Paper VI. The Lean evidence for VI covers that input. The binary decision rule, shorter tests and polynomial verification result in IX have no corresponding Lean claim.

## VIII. Exact arithmetic criteria and verification of Littlewood orders

Paper VIII uses written proofs. The [nine Python checks](../papers/exact-orders/README.md) exercise finite examples. The earlier Lean projects do not verify its two exact criteria or the new bounds on certificate verification.

## VII. Computing individual signs of high-order Littlewood polynomials

[Transport](../papers/individual-signs/lean/README.md) proves the alternating identity (10), the displacement calculation (12) and the transfer (13) with its hypotheses. The moment argument for signs assumes affine readings, distinct addressed orbits and an indexing of the sites. The construction of this layout, the decoder, arithmetic estimates, lift and complexity bound remain written proofs.

## VI. An arithmetic test for Littlewood orders

The [integrated project](../papers/arithmetic-test/lean/Full/README.md) is new in Version 2. It proves both theorems, including exact realization in every successful class and the simultaneous bound on exceptional lengths. The prime number theorem proof is included in the replay. See the [proof guide](../papers/arithmetic-test/lean/Full/GUIDE.md) and [kernel replay](../papers/arithmetic-test/lean/Full/replay.txt).

The [smaller projects](../papers/arithmetic-test/lean/README.md) from Version 1 include two partial proofs. [Margins](../papers/arithmetic-test/lean/Margins) proves a linear margin from an endpoint estimate and a counting argument for the first exception bound under arithmetic hypotheses. [Variation](../papers/arithmetic-test/lean/Variation) treats the residue averages, cancellation and pointwise bound before truncation to the grid.

## V. Reflection at the shortest length for Littlewood polynomials

The [integrated project](../papers/shortest-reflection/lean/Full/README.md) is new in Version 2. It proves the minimum statements, including the existence of exact witnesses and the exclusions for both reflections in the critical range. See the [proof guide](../papers/shortest-reflection/lean/Full/GUIDE.md) and [kernel replay](../papers/shortest-reflection/lean/Full/replay.txt).

The [smaller projects](../papers/shortest-reflection/lean/README.md) from Version 1 include two bounded projects. [Doubling](../papers/shortest-reflection/lean/Doubling) proves the doubling rule and derives minimum conclusions from explicit arithmetic and existence hypotheses. [CriticalBlock](../papers/shortest-reflection/lean/CriticalBlock) proves the critical block comparison at row 14 for the stated caps and parities.

## Reading the evidence for I–IV and the companion

Read each project's theorem statements together with the stated hypotheses. A named axiom check prints the axioms of a declaration. A dependency check traces selected intermediate statements. Kernel replay checks the logical declarations in the proof and its dependency closure, including imported results. Different projects can share dependencies, so replay counts should not be added as distinct theorems.

The axiom audits allow only `propext`, `Classical.choice` and `Quot.sound`. The Lean kernel, the standard axioms used, the execution environment, integrity of the inputs and the interpretation of the formal statements remain trusted.

## I. Maximum order

[Proof guide](OrderInterpolation/README.md) · [Build](OrderInterpolation/REBUILD.md) · [Statements](OrderInterpolation/Interpolation/Audit.lean) · [Transcript](OrderInterpolation/logs/verify.log)

For [paper I](../papers/order/maximum-order.pdf), §§12–15, `Interpolation.Plan.interpolate` supplies one integer polynomial meeting all the conditions in (20) for every finite profile within the given budgets. `Plan.all_roots` proves (19) at all the indicated primitive roots. `Plan.solve` proves the phase implication (7) under the specified linear tests for the real means, span conditions for the sequences and integrality conditions on their extensions. It includes cancellation of the low moments.

The interpolation polynomial need not be supported on the length of the sign vector. The proof uses all of its coefficients. Existence of a suitable vector of small means, the recurrence and span estimates for close phases, Fourier inversion and the asymptotic count are separate steps in the paper.

The recorded build checks 14 project modules, 82 named axiom profiles, 9 dependency lists and 25,395 types under replay.

## II. Least length

[Proof guide](ForcedLength/README.md) · [Build](ForcedLength/REBUILD.md) · [Statements](ForcedLength/LeastLength/Audit.lean) · [Transcript](ForcedLength/logs/verify.log)

For [paper II](../papers/minimum/least-length.pdf), §§2–4, 21 and 25, `LeastLength.characterize`, `integer_bracket` and `certificate` check the completed graph, the factor-two bracket and the arithmetic tests. `two_necessary` derives the power-of-two obstruction from a sign polynomial.

`attained_minimum` assumes the first test, the odd-prime divisibilities for shorter witnesses and one reflected exact witness. `integer_minimum` and `graph_minimum` use the respective arithmetic conditions, a finite margin, the shorter-length law and an implication from (8) to such a witness. The odd-prime norm argument, the actual existence proof and all asymptotic deductions remain in the paper. The [example at length 48](ForcedLength/check.py) illustrates the need for the large-order qualification at order eight.

The exclusion at 48 also has a short proof from internal review. Modulo seven, order at least eight forces divisibility by $(X-1)^7=X^7-1$. Thus each signed class sum vanishes modulo seven. The positions $6,13,20,27,34,41$ form one class and consist of three reflected pairs. Under symmetry their sum of signs lies in $\{-6,-2,2,6\}$, a contradiction. This argument uses reflection. The example alone says nothing about unrestricted signs at 48.

The recorded build checks 17 project modules, 123 named axiom profiles, 10 dependency lists and 16,162 types under replay.

## III. Failure of reflection

[Proof guide](SymmetryObstruction/README.md) · [Build](SymmetryObstruction/REBUILD.md) · [Statements](SymmetryObstruction/Obstruction/Audit.lean) · [Transcript](SymmetryObstruction/logs/verify.log)

For [paper III](../papers/reflection/reflection.pdf), §§3–5, `Obstruction.necessary` deduces (4) and (5) for any odd prime $p$, $s\ge0$ and $1\le r\le p$ from the power moments on a full interval. `Obstruction.Search.counts` checks the exhaustive search on eighteen positions, giving $48620,1564,44,4,0$.

For an even length congruent to 11 or 18 modulo 29, suppose each class size lies in $[29^s,2\cdot29^s)$. `Obstruction.upper` bounds the order by $28s+4$. `Obstruction.at_bound` shows that any sign vector at the bound is asymmetric and has one of the four normalized profiles. In fact `Obstruction.asymmetric` excludes equal reflected signs already at order at least $28s+1$.

`Obstruction.finite_obstruction` derives the size conditions from the dyadic bound, remainders and interval in (2) with the explicit margin $\delta29^{s+1}\ge29$. This part does not need the additional divisor $334639305$. `Obstruction.maximum` needs a sign vector of order at least $28s+4$ to conclude that the bound is attained. The existence argument, counts of actual signs, frequency of lengths and classification along doublings are separate results in the paper.

Two lengths from internal review illustrate the dependence on existence. With $s=2$ and $\delta=1/10$, the lengths $31\cdot1024=31744$ and $83\cdot512=42496$ have respective remainders $18$ and $11$ modulo 29. Both satisfy the finite margin and size conditions and allow all four profiles in the computation modulo 29. Neither can have order 60. Indeed $3\nmid n$ and $n^2<3^{60}$, violating the necessary norm bound at three. The lengths lack the extra divisor in (2). Theorem 1 of paper III requires that divisor and sufficiently large $s$.

The recorded build checks 21 project modules, 123 named axiom profiles, 10 dependency lists and 11,450 types under replay.

## III companion. A formal disproof

[Proof guide](SymmetryFailure/README.md) · [Build](SymmetryFailure/REBUILD.md) · [Conjectures](SymmetryFailure/Symmetry/Original.lean) · [Transcript](SymmetryFailure/logs/verify.log)

The [companion](../papers/companion/counterexample.pdf) presents two different constructions. The Lean project is self-contained relative to its pinned toolchain and libraries. It includes the 20 obstruction modules from Paper III unchanged, a finite Fourier argument and the proof connecting them. Its family proof has no hypothesis asserting the existence of a sign word.

### From moment equations to actual words

1. [The test](SymmetryFailure/Symmetry/Test.lean) uses independent biased signs. The bounds for every frequency give a positive probability of vanishing of the first $k$ moments at the chosen lengths. The result is a word with all $k$ moments zero over the integers.
2. [The conclusion](SymmetryFailure/Symmetry/Conclusion.lean) combines existence with the obstruction. For each positive multiple $t$ of eight, set $s=135488t$ and $k=28s+4$. The even length [lengthAt](SymmetryFailure/Symmetry/Lengths.lean) is given by the formula in §13. The theorem `Symmetry.family` gives the attained maximum under both conventions and excludes every reflected witness of order at least $k$. The four possible profiles occur equally often, each for at least $2^{\lfloor n/8\rfloor}$ labelled sign words. Opposite and reversed words are counted individually.
3. `Symmetry.counterexample` fixes $t=8$ and $k=30349316$. The length and the order in `Symmetry.original_unbounded` can simultaneously exceed any prescribed bound. The [polynomial](SymmetryFailure/Symmetry/Polynomial.lean) test uses integer divisibility by $(X-1)^k$ and degree $n-1$. The [partition](SymmetryFailure/Symmetry/Partition.lean) compares powers on complementary subsets of $\{0,\ldots,n-1\}$. In `Symmetry.disproof` even an exact witness need not have a reflected counterpart of order at least $k$.
4. [Counting lengths](SymmetryFailure/Symmetry/Density.lean) uses a smaller power of two in the spacing. The theorem `Symmetry.FrequencyLower.frequent_failures` supplies positive $C$ and a threshold such that for every integer $X$ above the threshold there is a finite set $E$ of lengths through $X$ with $X\le C\lfloor\log_2 X\rfloor\,|E|$. Every member has the failure and the four profile counts. This proves the lower estimate in Paper III's Theorem 2. The strict constants of (30) are in the written argument. The matching upper estimate, the claim about a fixed sequence of doublings and the full realization theorem of Paper III lie outside this formalization.

For $t=8$, the length itself has 5,265,591 binary digits. The [arithmetic check](SymmetryFailure/check.py) computes it. The SHA-256 of its unsigned shortest big-endian byte string is `f627cdbdba50e12cde75adc39d228ce965f8943919ae75287ba7013040f9320f`. This identifies the integer $n$. The formal proof certifies existence without listing the $n$ individual signs.

### At the 87-digit length

[Explicit](SymmetryFailure/Symmetry/Explicit.lean) checks the period, numerical parameters, least-multiple rule, exponent totals, degrees and inequalities on the displayed norm values. The theorem `Symmetry.Explicit.obstruction_at_n` rules out larger orders and symmetric words at 1,628. Any word at this bound must have one of four profiles. The theorem `Symmetry.Explicit.means_at_n` constructs bounded real means for each profile, using [29 shifts per round](SymmetryFailure/Symmetry/Box.lean) in steps of $L$.

The proof of sign existence at this particular integer is in §§3–12 of the companion, including the two [exact norm calculations](../papers/companion/check.py). Those computations and the actual attainment at order 1,628 are outside the Lean claims.

## IV. Eventual threshold

[Proof guide](ProfileMinima/README.md) · [Build](ProfileMinima/REBUILD.md) · [Statements](ProfileMinima/Nine/Thresholds.lean) · [Transcript](ProfileMinima/logs/verify.log)

For [paper IV](../papers/threshold/thresholds.pdf), §§8–11, `Nine.condition_iff` and `Nine.original_iff` start from (4) and the parities of the actual class sizes. The proof uses integral differences on nine entries. It avoids the cyclotomic comparisons (11) and (12).

For $k=6t+r\ge6$ with $0\le r<6$, `Nine.per_residue` checks the three columns of the table, which correspond to lengths prime to three. `Nine.same_attainer` gives a reflected minimizer attaining both costs simultaneously in rows 1 and 3. `Nine.A9`, `Nine.B9` and `Nine.finite_terms` give the maxima over all residues with either choice of reflection. The formula for $B_9$ is verified for $r=1,3$, which covers every $k$ in range with $k+1$ a power of two.

The minima here are for formal class totals subject to (4). Passing to actual signs, proving the asymptotic thresholds and analyzing finer resolutions are separate steps. The recorded build checks 24 project modules, 196 named axiom profiles, 12 dependency lists and 7,587 types under replay.

### Why a single residue can cost more with reflection

Paper IV takes the maximum of the minimum costs over length residues. The table in §10 concerns lengths prime to three. Here is a different residue. At $k=8$ and $P=9$, the minimum of $9\max_i |S_i|$ for $n\equiv6\bmod18$ is 27 without reflection and 54 with reflection. Yet the overall maximum $A_9$ at this order is 198 in both cases. These are formal profiles. Whether a short word realizes either profile is a separate question.

Center the indices by replacing each $S_i$ with $S_{i+7}$, with indices modulo nine. The entries at $-1,0,1$ are even and the others odd. The required reflection is now $S_{-i}=S_i$. A cyclic shift preserves polynomial divisibility.

Suppose $\max_i|S_i|\le5$. Reduce (4) modulo $X^3-1$. Since $(X-1)^3\equiv-3X(X-1)$, we get $(X-1)^8\equiv-27(X-1)^2$. Thus the sum on each triple $i,i+3,i+6$ is a multiple of 27. Each has magnitude at most 15, so all three are zero. In (4) we may write $S\equiv(X-1)^8 G\bmod X^9-1$. Since the triple totals vanish, $X^3-1$ divides $S$. Thus $X^2+X+1$ divides $G$, being coprime to $X-1$ over the rationals. The factor is monic, so the quotient is integral. Modulo three this gives the factor $(X-1)^{10}$ in $(X-1)^8G$, while $X^9-1$ becomes $(X-1)^9$. Hence all nine coefficients of $S$ are multiples of three.

An odd entry therefore has absolute value at least three. With reflection the central entry must vanish, since it is even and divisible by three. Its two partners at indices three and six are equal and odd. The sum of that triple cannot vanish. This proves both lower bounds.

For attainment take, in the same centered order starting at zero,

$$
(0,0,-3,-3,-3,3,3,3,0),\qquad (-6,-6,3,3,3,3,3,3,-6).
$$

For a direct check, multiply the following coefficient vectors by $(X-1)^8$ modulo $X^9-1$, respectively.

$$
(-21,21,53,60,39,0,-39,-60,-53),
$$

$$
(117,117,71,0,-63,-88,-63,0,71).
$$

## Rebuilding

For each project enter its own directory and use the linked build guide. The reference math library is Mathlib at `c44e0c8ee63ca166450922a373c7409c5d26b00b` with Lean 4.19.0. The native route requires the built library and the right Lean version on the path. The Windows archive route verifies the additional compiler, package and cache inputs listed in each project. External toolchains and Mathlib caches are not redistributed here.

The top-level [verification script](../verify.py) can check the saved evidence and run the Python examples without those inputs. A new kernel check requires the separate rebuild.
