# Littlewood polynomials of least length for a prescribed order at one

Finite arithmetic for §§2–4, 21 and 25.

[How to rebuild](REBUILD.md) · [Named audit](LeastLength/Audit.lean) · [Kernel replay](Replay.lean)

## What is proved

For every positive integer $k$ the project verifies the completed graph in (4) and (6), the dyadic bracket in §4 and the two finite tests of §25. It derives the power-of-two obstruction (5) from the sign polynomial. The minimum assertions are **conditional**.

* [LeastLength.attained_minimum](LeastLength/Minimum.lean) uses the first integer test, the necessary odd-prime divisibilities on shorter witnesses and one reflected exact witness at $n$. It proves both minima are $n$.
* [LeastLength.integer_minimum](LeastLength/Consequences.lean) uses both integer tests, an explicit finite margin, the same divisibility law and a local sufficiency implication. [LeastLength.graph_minimum](LeastLength/Consequences.lean) uses (27)–(28) in place of the integer tests.
* [LeastLength.certificate](LeastLength/Consequences.lean) needs only $k,B>0$ and the first test. It gives the entire list of powers dividing $m$, the dyadic part, the first missing powers, the equivalence for the second finite test, and $\log m\le\mu(k)\le\log n$.

The proof does not establish the analytic existence theorem, the scale at which it applies, a limiting ratio, or an asymptotic count.

## From signs to the two minima

[Signs.lean](LeastLength/Signs.lean) uses a function from natural numbers to integers and constrains precisely its first $z$ values to be $\pm1$. The polynomial has exactly those coefficients. `Ordinary k z` requires $z>0$ and divisibility in $\mathbb Z[X]$ by $(X-1)^k$. `Reflected k z` adds nondivisibility by $(X-1)^{k+1}$ and $\epsilon_{z-1-j}=(-1)^k\epsilon_j$ at every $j<z$. Both components of `Minima` are least-element statements. They include attainment and quantify over every smaller positive length.

There are two application inputs.

1. `ShortLaw k n` requires, for every ordinary witness length $z<n$ and every odd prime power $p^a$, that $z^{\phi(p^a)}<p^k$ implies $p^a\mid z$. This is the odd-prime argument in §2. The norm calculation is outside this proof.
2. `Supply k n C` requires the implication from the two inequalities of (8) at this particular $k,n,C$ to a reflected exact witness there. The second inequality is pointwise over all odd primes. To supply it via Theorem 2 one must establish the scale, fixed constants and sufficiently large parameters in that application. The finite slack hypotheses are $(1+\delta)k\le U$ and $1/\sqrt{\log n}\le\delta$. Their combination pays for the first inequality of (8).

For (5), reduce the polynomial modulo two to $J_z=1+X+\cdots+X^{z-1}$. Write $T=2^{v_2(z)}$. Frobenius gives

$$J_z(X)(X-1)=(X-1)^T J_{z/T}(X)^T.$$

If $k\ge T$, cancelling $(X-1)^T$ would leave a multiple of $X-1$ equal to $J_{z/T}^T$. Evaluation at one contradicts the oddness of $z/T$. This is `two_necessary`.

## Graph on all odd prime powers

[Graph.lean](LeastLength/Graph.lean) handles any nonempty finite collection of positive jumps and weights, with ties allowed. Its coordinate $x$ is the logarithm of length. `Graph.strict` selects $x$ below the jump and `Graph.closed` includes equality. Positive weights give the lower bound for the infimum. Gaps on either side give attainment and the opposite inequality. At any positive point the two inequalities characterize the crossing.

[Rows.lean](LeastLength/Rows.lean) indexes powers by $(p,a)$ with $p$ prime, $p>2$ and $a>0$. Each contributes one $\log p$ at $k\log p/\phi(p^a)$. [Levels.lean](LeastLength/Levels.lean) defines `minus` and `plus` in the paper’s $v$ coordinate. The lemmas `mem_below` and `mem_through` quantify over all valid rows, with no bound on $p^a$. [Complete.lean](LeastLength/Complete.lean) defines $\mu(k)$ as the actual infimum in (4), proves it agrees with the finite crossing, and sets `lower k` to $\exp(\mu(k))$. The lemmas `completed` and `characterize` prove (6) and its converse.

The cutoff follows from [Cutoff.lean](LeastLength/Cutoff.lean). If $u=p^a>16k^2$ put $c=\lfloor u/(3k)\rfloor$. Then $c\ge5k$, $u<3k(c+1)\le c^2\le2^c$, and $2kc\le\phi(u)$. Consequently $p^{2k}<2^{\phi(u)}$. The omitted jumps lie below $(\log 2)/2$, whereas the row $(3,1)$ forces the crossing higher. Thus the finite calculation applies even at $k=1$.

## Exact integer comparisons

[Cost.lean](LeastLength/Cost.lean) converts both logarithmic comparisons. For integer $z\ge2$, `forced k z` multiplies one $p$ for each power satisfying $z^{\phi(p^a)}<p^k$. Equality is excluded. `lower_test` proves that this product is at most $z$ exactly when $L(k)\le z$. [Dyadic.lean](LeastLength/Dyadic.lean) proves that the first successful $z=2^b$ with $b>0$ satisfies $b\le k$ and $2^{b-1}<L(k)\le2^b$. At $b=k$ the product is empty since $2^{\phi(p^a)}\ge p$.

[Compulsory.lean](LeastLength/Compulsory.lean) takes $U=2^{\lfloor\log_2 k\rfloor+1}$ and $n=Um$. The first test is $m=\mathrm{forced}(k,n)$. On a shorter ordinary witness the same powers are compulsory by monotonicity and `ShortLaw`. [Products.lean](LeastLength/Products.lean) counts distinct exponents of each prime and proves divisibility by the whole product. In particular the proof never treats powers of the same prime as coprime. The factor $U$ is forced separately by (5), giving the contradiction $n\mid z$ for $0<z<n$.

[Exact.lean](LeastLength/Exact.lean) proves that the powers selected by the first test are precisely those dividing $m$. [Plateau.lean](LeastLength/Plateau.lean) proves the two implications from (28). Its first equality supplies the first test. Its second equality excludes every first missing power from the sum at $\mu(k)$, hence bounds its jump by $\mu(k)$.

[Missing.lean](LeastLength/Missing.lean) uses $q_p=p^{v_p(m)+1}$. [OddPart.lean](LeastLength/OddPart.lean) proves these are unchanged on passing to $n$ and that the second test

$$(Bn)^{\phi(q_p)}\ge k^{\phi(q_p)}p^k$$

is equivalent to the missing-order bound of (8) with $C=\log B$. Here equality is allowed. Only rows through $16k^2$ need be checked. In fact the first test already implies $n\ge2k$. Otherwise $m=1$, and for $k\ge3$ the inequality $(2k-1)^2<3^k$ forces a factor of three. At $k=1,2$ use $U$ directly.

## An example of the sufficiency boundary

The separate [integer tests](check.py) compare the graph and bracket for $1\le k\le96$ and enumerate all 131,070 nonempty sign strings of length at most 16. The exact tests also exhibit $k=8$, $U=16$, $m=3$, $n=48$, $B=5$ and $\delta=1$. Both tests and the dyadic margin hold, yet there is no reflected witness of order at least eight at that length.

The script splits the 24 free signs into two groups of 12. It first compares the four even centered moments. A second calculation splits by parity of the free index and compares the first eight coefficients of the polynomial expanded at one. Each side gives 4,096 different coefficient vectors, and no vector has its opposite on the other side. This example illustrates why the local supply premise cannot be dropped. It is a regression test outside Lean and gives no counterexample to an eventual statement.
