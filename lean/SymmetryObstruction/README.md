# When equal-moment partitions cannot be symmetric

Finite obstruction for §§3–5 at the prime 29.

[How to rebuild](REBUILD.md) · [Named audit](Obstruction/Audit.lean) · [Kernel replay](Replay.lean)

## What is proved

Let $n$ be even with remainder 18 or 11 modulo 29. For all 29 residue classes assume that the actual size $N_i$ satisfies $29^s\le N_i<2\cdot29^s$. Write $k=28s+4$.

* [Obstruction.upper](Obstruction/Bound.lean) proves that no sign sequence on the full interval has order above $k$. [Obstruction.at_bound](Obstruction/Bound.lean) proves that every sequence of order at least $k$ has exact order $k$, fails symmetry and has a unique one of four possible vectors of class sums.
* [Obstruction.asymmetric](Obstruction/Pairs.lean) already rules out equal mirrored signs at order at least $28s+1$. The argument uses nine pairs and requires no search. It concerns equal signs, irrespective of the reflection convention for odd orders.
* [Obstruction.finite_obstruction](Obstruction/Obstruction.lean) takes the dyadic bound, remainders and interval from (2) with the explicit finite margin $\delta 29^{s+1}\ge29$. It gives the upper bound, rigidity at the bound, and exact classification of the four vectors satisfying (4) and (5). The additional divisor $334639305$ is unnecessary here.
* [Obstruction.maximum](Obstruction/Obstruction.lean) takes one witness of order at least $k$ as input. Then $k$ is the greatest attainable order under both conventions, with no witness satisfying the required reflection under either convention.

The finite obstruction is unconditional under its displayed size and arithmetic hypotheses. **Realization remains separate.** In particular no existence, number of witnesses, frequency of lengths or dyadic classification follows from checking the four vectors alone.

## Literal interval and quotient reduction

[Moments.lean](Obstruction/Moments.lean) uses integer functions on the natural numbers with sign constraints at every $0\le j<n$. The orders are defined by ordinary integer power sums, starting with power zero. Exact order requires a nonzero next sum. Multiplication by $j$ sends $\binom jt$ to $t\binom jt+(t+1)\binom j{t+1}$. This identity implies the required zero binomial sums by induction. [Expansion.lean](Obstruction/Expansion.lean) substitutes $1+X$ and then undoes the substitution to prove divisibility in $\mathbb Z[X]$.

[Cyclic.lean](Obstruction/Cyclic.lean) derives the quotient step for an arbitrary prime $p$. With $D=X-1$, reduction modulo $p$ shows that $D^p-(X^p-1)$ is $p$ times an integer polynomial. Evaluating at one shows this polynomial has a factor $D$. Iteration reduces $D^{(p-1)s+r}$ to $p^sD^r$ times an integer polynomial modulo $X^p-1$ for $r\ge1$.

[Reduction.lean](Obstruction/Reduction.lean) and [Fold.lean](Obstruction/Fold.lean) use the ordinary monic remainder. Grouping the original monomials by their exponents modulo $p$ gives its actual coefficients $S_i$. Taking out the scalar $p^s$ leaves an integral representative. Expansion at one modulo $p$ now supplies (5). [Obstruction.necessary](Obstruction/Residues.lean) combines this proof with balance, parity and absolute-value bounds. It proves (4) and (5) for every odd prime, $s\ge0$ and $1\le r\le p$, including the manuscript’s entire range. No quotient-ring assumption is left over.

## The two translations

[Interval.lean](Obstruction/Interval.lean) proves the class-size formula by a bijection and transports reflection through the map $j\mapsto n-1-j$. [Scale.lean](Obstruction/Scale.lean) derives the size assumptions from a finite margin. [Block.lean](Obstruction/Block.lean) shows that the normalized signed vector vanishes outside the eighteen consecutive odd classes and has entries in $\{-1,1\}$ inside. The starting index is 0 for remainder 18 and 11 for remainder 11. [Shift.lean](Obstruction/Shift.lean) proves translation invariance in both directions for every prefix of binomial congruences by Pascal’s identity. Equal mirrored signs on the eighteen entries could never give a balanced sum because the nine equal pairs would have to contain nine positives.

## Exhaustiveness and exact counts

With $S$ the set of positive indices in the translated word, [Vector.lean](Obstruction/Vector.lean) identifies its signed binomial sums with

$$D_j(S)=2\sum_{i\in S}\binom ij-\binom{18}{j+1}.$$

[Search.lean](Obstruction/Search.lean) and [Enumeration.lean](Obstruction/Enumeration.lean) enumerate $c$-element subsets of $[0,n)$ with prescribed sum $t$. Every such subset satisfies $c(c-1)/2\le t\le nc-c(c+1)/2$. For nine positives, the first degree congruence therefore permits only $t=62$ or $91$. The recursion tests whether the largest possible element is included. [Profiles.lean](Obstruction/Profiles.lean) proves uniqueness after projection from lists to sets.

The kernel evaluates the filtered lists in [Computation.lean](Obstruction/Computation.lean). [Search.counts](Obstruction/Patterns.lean) concerns the actual finite sets of subsets. It gives the successive counts **48,620 · 1,564 · 44 · 4 · 0** through indices zero to four. The four surviving positive sets at index three are

* $A=\{0,1,2,3,6,8,13,14,15\}$,
* $B=\{0,1,5,6,7,8,10,12,13\}$,
* their respective complements in $[0,18)$.

[Translate.lean](Obstruction/Translate.lean) proves their admissibility on either translated block, uniqueness of the recovered positive set and the five signed sums for $A$. At index four the remainders for $A,B,A^c,B^c$ are $26,3,3,26$. Thus no candidate passes the additional test for order $28s+5$.

## Independent finite checks

[check.py](check.py) joins the two length-nine halves by opposite centered moment vectors. The counts and four sets agree. The script constructs 16 literal assignments with the specified class sums alone and checks the quotient conditions in 6,730 tests on sign words and 220 tests at higher multiplicities on integer polynomials. These supplementary checks do not replace the kernel computation.
