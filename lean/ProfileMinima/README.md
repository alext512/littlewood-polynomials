# Sharp thresholds for equal-moment partitions

Exact finite costs at modulus nine for all orders from six onward.

[How to rebuild](REBUILD.md) · [Named audit](Nine/Audit.lean) · [Kernel replay](Replay.lean)

## Exact statements

For every $k=6t+r\ge6$ with $0\le r<6$, both with and without reflection, [Nine.A9](Nine/Thresholds.lean) proves

$$A_9=d(k)+3c_r\,3^t,\qquad(c_0,c_1,c_2,c_3,c_4,c_5)=(1,2,4,3,3,6).$$

Here $d(2s)=2\cdot3^s$ and $d(2s+1)=3^{s+1}$. In rows $r=1,3$, [Nine.B9](Nine/Thresholds.lean) proves

$$B_9=2\cdot3^{\lfloor k/2\rfloor}+2\cdot3^t.$$

[Nine.finite_terms](Nine/Thresholds.lean) includes attainment for every even length and shows that these two odd rows cover every case in this range with $k+1$ a power of two. Both maxima are greatest elements in sets of actual minima. Every residue has a positive even representative. The length may have either reflection convention. No analytic existence, approximation at higher resolutions or asymptotic threshold is asserted.

## Original coordinates and costs

[Polynomial.lean](Nine/Polynomial.lean) encodes $x$ by $\sum_{i=0}^8 x_i X^i$ over the integers. An unrestricted integer polynomial $G$ is allowed in (4). Multiplication by $X-1$ modulo $X^9-1$ acts as $\Delta x_i=x_{i-1}-x_i$. The difference before reduction is exactly $x_8(X^9-1)$. Uniqueness of representatives and monic division give **both directions** of [Nine.condition_iff](Nine/Polynomial.lean).

[Original](Nine/Interpretation.lean) uses class sizes counted directly on $0\le j<n$, parities modulo two and, when requested, the rule $x_{n-1-i}=(-1)^k x_i$. [Parities.lean](Nine/Parities.lean) proves the size formula by a bijection. [Rotate.lean](Nine/Rotate.lean) and [Interpretation.lean](Nine/Interpretation.lean) transfer the polynomial condition, parities, reflection, both costs and minima through the shift with center $5(n-1)\bmod9$. The costs are $9\max_i|x_i|$ and $\sum_i|x_i|$. There is no bound imposed by the class sizes.

## The table

For $n\equiv\pm1,\pm2,\pm4\bmod9$ the first correction in units of $3\cdot3^t$ is $C$. Each entry gives the parameter triple $(x,a,b)$ or $(y,a,b)$ followed by $C$.

| $r$ | $\pm1$ | $\pm2$ | $\pm4$ |
| --- | --- | --- | --- |
| 0 | $(-1,0,2)$ · 1 | $(0,0,1)$ · 0 | $(-1,0,-1)$ · 1 |
| 1 | $(-1,-2,0)$ · 2 | $(0,0,1)$ · 2 | $(-1,0,1)$ · 2 |
| 2 | $(-1,-2,0)$ · 1 | $(2,0,1)$ · 4 | $(-1,0,1)$ · 1 |
| 3 | $(-1,0,0)$ · 0 | $(0,-2,-1)$ · 3 | $(-1,0,-3)$ · 3 |
| 4 | $(-3,2,-2)$ · 3 | $(0,2,1)$ · 0 | $(-3,2,1)$ · 3 |
| 5 | $(1,-2,2)$ · 6 | $(-2,-2,-1)$ · 3 | $(1,-2,-1)$ · 3 |

[Arithmetic.lean](Nine/Arithmetic.lean) stores the actual triples and constructs the deviations $v$ of (10). For $r=1,3$ the central sums $\sum_{j=0,3,6}|v_j|$ are $6,0,6$, giving the second cost $2\cdot3^{\lfloor k/2\rfloor}+3^{t-1}D$ with $D=6,0,6$ respectively. [Nine.same_attainer](Nine/Bottleneck.lean) proves that a single reflected profile attains both relevant minima against **all** profiles. [Nine.per_residue](Nine/Thresholds.lean) states the minima before centering.

## Integer proof of sharpness

1. [Projection.lean](Nine/Projection.lean) uses two differences on a triple of sum zero. This rotates the triple and multiplies it by $-3$. The sum, parity and divisibility conditions together force the projection of any competitor at or below the table cost to be (9) up to sign. [Gain.lean](Nine/Gain.lean) proves this separately for both costs.
2. On the subgroup $F$ of rows with all three projected sums zero, [Differences.lean](Nine/Differences.lean) identifies $F\cap\Delta^{a+1}\mathbb Z^9=\Delta^a F$. [Thirds.lean](Nine/Thirds.lean) verifies $\Delta^6=3U$ on $F$ with an explicit integral inverse for $U$. Thus, fixing the projection, [Lattice.lean](Nine/Lattice.lean) gives exactly $3^{t-1}\Delta^{5+r}F$ for the differences of possible lifts before the parity tests.
3. [Witness.lean](Nine/Witness.lean) checks integer preimages for each of the eighteen rows at $t=1$ and for the corrections $v+Uv$ in $\Delta^{5+r}F$. [Exchange.lean](Nine/Exchange.lean) proves that these two tests lift the witnesses by induction. The leading part changes by a factor of 27 in the next row of the same residue, while six differences on that part multiply it by $-27$.
4. [Constraints.lean](Nine/Constraints.lean) and [Exclusion.lean](Nine/Exclusion.lean) bound the cost of **any** permitted deviation. All have the prescribed parity and triple sums zero. For $r\ge1$ they agree with the table modulo three. In the first column at $r=5$ the additional test $v_4-v_1\equiv3\pmod9$ prevents the side triple from vanishing. Its entries are even multiples of three, so one is at least six. No reflection is used here.
5. [Lower.lean](Nine/Lower.lean) and [Table.lean](Nine/Table.lean) prove the cost inequalities and equality on the reflected witnesses. [Profiles.lean](Nine/Profiles.lean) handles $n\equiv0,3,6\bmod9$ by small explicit profiles. [Maxima.lean](Nine/Maxima.lean) proves existence of each minimum and takes the maxima. [Formula.lean](Nine/Formula.lean) simplifies the scales.

This route avoids cyclotomic inputs. It does not separately certify the expansions (11) and (12).

## Supplementary computation

[check.py](check.py) uses ordinary successive integer antidifferences on 594 profiles in the original coordinates, including orders 600–605. Independently, it builds the images of $\Delta^{5+r}F$ modulo nine from six generators. Lifting to residues modulo eighteen with the required parity gives 9,828 cases. For a triple of fixed residues to sum to zero below a proposed ceiling, the sum of its three largest permitted entries must be nonnegative. This test recovers all first-cost exclusions. The absolute sums on central triples recover the relevant second-cost exclusions. No matrix or preimage certificate from the Lean proof is used in this computation.
