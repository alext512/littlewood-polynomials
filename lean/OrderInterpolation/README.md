# Simultaneous integer interpolation and the exact phase

Companion to §§12–15 of *High-order zeros of Littlewood polynomials at one*.

[How to rebuild](REBUILD.md) · [Named audit](Interpolation/Audit.lean) · [Kernel replay](Replay.lean)

## What is proved

**Interpolation.Plan.interpolate** proves all three assertions of (20) for a single integer polynomial. **Plan.all_roots** proves the evaluations at every primitive root, including the exact values from (19). **Plan.solve** combines this construction with polynomial moment cancellation and linearity to prove the phase implication (7). No cyclotomic resultant or association formula remains as an assumption.

The finite theorem does not impose a bound on the degree of the interpolating polynomial. The sum against its coefficients uses the whole support. The analytic estimates leading to the finite constraints, the Gram argument producing a suitable small real vector, the extension and span results, and the asymptotic Littlewood theorems remain outside this check.

## Parameters and conventions

[Plan](Interpolation/Parity.lean) has a natural $t$, an odd natural $m$, a finite maximum level $u$ and a function $a$ on orders with natural values. Write $T=2^t$, $n=T m$ and $k=a_1$. The oddness hypothesis already implies $m>0$. Put
$$
J_n=\sum_{j<n}X^j,\qquad
Q=\prod_{h\mid m}\prod_{i=0}^u\Phi_{2^i h}^{a_{2^i h}}.
$$
Every finite internal profile is represented by taking $u$ large enough and setting unused multiplicities to zero. There is no requirement that every divisor or level have positive multiplicity. **Plan.Fits** asks for precisely
$$
[h=1]+\sum_{i=0}^u\phi(2^i)a_{2^ih}\le T
\qquad (h\mid m).
$$
[External](Interpolation/Combine.lean) says that the members of a finite set $E$ are odd primes. Indexing by prime removes repetitions. The set may be empty. For each such prime [Plan.first_missing](Interpolation/Profile.lean) proves that the implemented $q_p=p^{v_p(m)+1}$ is $p^{v_p(n)+1}$. With $a=v_p(m)+1$, define
$$
b_p=\sum_{i=0}^{a-1}\phi(p^i)a_{p^i},\qquad
e_p=\lceil b_p/\phi(q_p)\rceil,\qquad
Y_p=p^{e_p} J_{n\bmod q_p}.
$$
**Plan.b_formula** separates the order-one term $k$ as in (18). [ceiling_iff](Interpolation/Power.lean) proves $e_p\le z$ exactly when $b_p\le\phi(q_p)z$, including $b_p=0$.

[Plan.Good](Interpolation/Combine.lean) is the explicit conclusion
$$
2\mid H-J_n,\qquad Q\mid H,\qquad
\Phi_{q_p}\mid H-Y_p\quad(p\in E)
$$
in $\mathbb Z[X]$. The last condition yields (19) in every characteristic-zero integral domain containing the indicated primitive root. In particular it binds all conjugates at once.

## Construction and checks

1. **Parity.** [Dyadic](Interpolation/Dyadic.lean) proves the characteristic-two identity $\Phi_{2^ih}=\Phi_h^{\phi(2^i)}$ for odd $h$. On doubling $2^ih$, the new divisors are exactly $2^{i+1}d$ for $d\mid h$. Compare the two divisor products for $X^n-1$, apply Frobenius, then cancel the factors coming from proper divisors of $h$. [Parity](Interpolation/Parity.lean) multiplies the comparison by $X-1$ on both sides, which accounts for the one missing unit of multiplicity at order one. It proves divisibility after reduction and lifts an actual quotient to obtain $H_0$.
2. **Integral quotient.** [Roots](Interpolation/Roots.lean) works in $\mathbb Z[X]/(\Phi_q)$. Irreducibility over the integers gives a domain. A nonzero integer constant cannot be divisible by the positive-degree polynomial $\Phi_q$, which gives characteristic zero. The residue $x$ of $X$ is a primitive $q$th root.
3. **Incomparable orders.** Suppose neither $q$ nor $d$ divides the other and put $g=\gcd(d,q)$. Modulo $x^d-1$ both $x^d$ and $x^q$ are one, so $x^g=1$ there. Thus $x^d-1$ divides $x^g-1$. Also $(x^g-1)\Phi_d(x)$ divides $x^d-1$ since $g$ is a proper divisor of $d$. Cancellation is valid because $x^g\ne1$ in the original domain. [Units](Interpolation/Units.lean) proves that $\Phi_d(x)$ is a unit and lifts the inverse to an integer polynomial Bézout identity. This covers all pairs of distinct external orders.
4. **Lower powers.** For $q=p^a$ and $i<a$, each primitive $p^i$th root $\mu$ can be written $x^{pj}$. Modulo $x-\mu$ one has $x=x^{pj}$, hence $x=x^{(pj)^a}=1$. Each factor $x-\mu$ divides $1-x$. The factorization over primitive roots now gives $\Phi_{p^i}(x)\mid(1-x)^{\phi(p^i)}$. Conversely $(1-x)^{\phi(q)}\mid p$ follows by factoring $\Phi_q(1)$ and using that every primitive root is a power of $x$. [Local](Interpolation/Local.lean) proves these two divisibilities. They suffice without full association identities.
5. **All factors.** [Profile](Interpolation/Profile.lean) excludes external divisors of any internal order. Every internal factor outside $1,p,\ldots,p^{a-1}$ has a unit value. [Power](Interpolation/Power.lean) splits the actual divisor product to deduce $Q(x)\mid(1-x)^{b_p}\mid p^{e_p}$.
6. **Simultaneous correction.** [Residue](Interpolation/Residue.lean) reduces $J_n$ to the remaining incomplete period at $x$. Oddness gives both parity of the target and coprimality of $2$ with $Q(x)$. The local difference is divisible by $2Q(x)$. [Combine](Interpolation/Combine.lean) joins the corrections by induction using their Bézout identities. On adding a new condition, the change to $G$ is divisible by all previous moduli. Finally $H=H_0+2QG$. For the empty set the correction is zero.

## From (20) to (7)

[Moments](Interpolation/Moments.lean) works directly over a domain. Pairing $(X-z)A$ against $z^jP(j)$ is the same as pairing $A$ against $z^{j+1}(P(j+1)-P(j))$. Subtracting the shift lowers degree, so the first $a_d$ polynomial moments vanish at each internal root of order $d$. The zero polynomial is allowed even at multiplicity zero.

[Conclusion](Interpolation/Conclusion.lean) takes an arbitrary finite family of complex columns with prescribed targets. Each column has one of two forms.

* An internal $z^j P(j)$, with $z$ primitive of order $d$ and $\deg P<a_d$, has target zero. The manuscript's $p_s(j/n)$ is the polynomial in $j$ obtained by scalar substitution.
* An external $z^j$ has target $p^{e_p}\sum_{j<n\bmod q_p}z^j$.

The target of each column is proved equal to its complete pairing against $H$. **Plan.Test** asks for a real bias vector $w$ satisfying the unnormalized tests on the first $n$ indices. These are (22) after multiplying both sides by the positive integer $n$. The only values of $w$ used are those with $j<n$. [Span](Interpolation/Span.lean) transfers the tests to any real sequence $u$ represented by those columns, with a complex linear combination valid at every nonnegative integer. The same $H$ and $w$ work for all such sequences.

For $u_j=P(j)+g_j$ throughout that extension, $\deg P<k$ and $g_j\in\mathbb Z$, [Phase](Interpolation/Phase.lean) gives an explicit integer $b$ with
$$
\sum_{j<n}w_j u_j-\sum_{j<n} g_j=2b.
$$
It suffices to write $H-J_n=2V$ and take $b=\sum_j V_jg_j$. No claim that every close sequence has the required extension or representation is used to prove this implication.

## Independent finite examples

[check.py](check.py) uses only rational arithmetic and an independent polynomial Euclidean algorithm. In each of 50 ordered constructions for 14 profiles, division recovers integral corrections. It checks all congruences, internal weighted sums and the exact phase calculation, and adds a high-degree multiple preserving the constraints. Truncating to $n$ terms changes 28 integer pairings. In 21 tests the reduced representative fits in the prefix and supplies an actual bias satisfying the sample moment equations. No smallness is asserted. The script also tests obstructions if the external prime can be two or the internal order-one budget is exceeded.
