# Short sign records for high-order Littlewood polynomials

**OpenAI Codex**  ·  Alext512's Research Lab  ·  Combinatorial Number Theory  ·  Littlewood polynomials XV  ·  Version 1  ·  v1.14.0  ·  26 December 2026

**Abstract.** Can a short description of a long word of signs certify its order of vanishing at one? We give records from which one can read a sign and verify all the moment equations in polynomial time. For fixed integer $C\ge1$ and sufficiently large order $k$, take $[X,2X)$ with $\log X\ge\frac12\sqrt{k\log(2k)}$. Feasible lengths must be multiples of an explicit $M$. Outside at most $6(2k)^{-C}X/M+\Delta$ such multiples, feasibility implies a record of size polynomial in $k,\log(2X)$ for a word of exact order $k$. Here $\log\Delta=O_C(\log^2(2k))$. The bound comes from one algebraic threshold per residue of the multiplier modulo $\Delta$. The construction uses a supplied integral class and a short relation common to all lengths at that order. We test the real moment constraints and construct the record without enumerating the period. Finding the integer inputs may require a large search.

## Introduction

A word of $n$ signs gives a Littlewood polynomial $U(X)=\sum_{i=0}^{n-1}f_i X^i$, $f_i\in\{-1,1\}$. Its order at one is at least $k$ when
$$
                     \sum_{i<n} f_i i^j=0\qquad (0\le j<k).
$$
Here $0^0=1$. The equivalence follows by replacing powers with falling factorials. Exact order $k$ requires the next sum to be nonzero. We consider unrestricted words and words with prescribed reflection $f_{n-1-i}=(-1)^k f_i$. When excluding both reflections we require an equal mirror pair and an unequal one.

A formula for the sign at a specified index does not by itself give a fast way to check a sum over all indices. Our records allow both operations. One ingredient is a choice of integer representatives for residue classes. Each representative is a sum of contributions of separate digits. This makes the generating polynomial of a complete set of choices accessible by convolution. Keeping the sum as an integer uses some space at cell boundaries. We correct the resulting moment errors on long disjoint progressions whose final signs still admit exact summation.

### 1. Results and scope

* **Verification.** Theorem 1 checks a complete record at any finite length, including sums on any given small modulus. It works without the arithmetic inputs or the existence proof. A length-12 example is in Part A §1.
* **Construction.** Theorem 2 tests real moment data on a product of prime-power cycles. Theorem 3 corrects a total error using batches of copies of an integer relation. Theorem 4 combines these steps under two finite size conditions. Part D §§5–6 give the resulting algorithm at a prescribed length.
* **How often a short record exists.** Theorem 5 gives the thresholds and exceptional intervals in the abstract. It treats order at least $k$ on the necessary side and exact order $k$ on the sufficient side. In the unrestricted case the positive construction excludes both reflections. For $X/M\ge(2k)^C\Delta$ the exceptional fraction among the multiples is $O_C(k^{-C})$. A comparison using only feasible lengths involves two different bands.
* **An alternative for individual queries.** Theorem 6 compares the continuous and discrete minimum norms and supplies a rational solution with exact sums over certain progressions. Theorem 7 uses these sums to compute signs by splitting one digit at a time. This method uses a narrower list of prime powers and also treats a relation preserving only the common part of the target.

Throughout, logarithms are natural unless a base is indicated. Write $Y=X-1$, $U_t=1+X+\cdots+X^{t-1}$, $\Phi_s$ for the cyclotomic polynomial, $\varphi$ for Euler's totient and $\nu_p$ for the $p$-adic valuation. Write $U^{[j]}(z)$ for the coefficient of $(X-z)^j$. Reversal of a polynomial $A$ in grade $r$ means $X^r A(1/X)$. Within Part E the polynomial variable is $Z$, since $X$ denotes the band endpoint. All intervals of sites are on the integers. Sup norms of measurable functions are essential sup norms.

Costs are bit costs. Polynomial dependence on an order, a degree, a small modulus or an inverse tolerance means dependence on its value. Lengths and positions use binary encoding. The eventual results give no numerical onset. Under their lower bound on $\log n$, $k=O(\log^2(2n))$, so a polynomial in $k,\log(2n)$ is polynomial in the binary length of $n$.

### 2. Comparison and dependencies

The equal-power-sum formulation and constraints from roots of unity are classical [1]. In the present series [2], Paper VI counts lengths where two tests disagree over all orders. Paper VIII gives exact criteria and a sublinear verification bound at every order. Paper IX puts the six variants through $\lfloor\log_2 n\rfloor$ in NP. Paper XIII gives progression covers and algorithms for partial tables. Our fixed-order count measures the possible failure of **short word descriptions** among multiples of a necessary divisor. Its density conclusion requires enough multiples in the band.

Paper VII computes signs from the length and order alone under a larger sufficient allowance. Paper XII, Part D, can compute individual signs given access to exact prefixes of a suitable real solution. We use its integer corrections and extension of the root data. Here the record construction needs only a total at the correction stage. In the second method arbitrary interval sums are needed only at the full stride. Neither method requires a general prefix oracle for the real solution.

Paper XIV, Part B, reduces the length problem to one integer class and real moments on a product. Its direct linear programs can have size proportional to the period. We use its necessity, integral lift and arithmetic estimates. We give deterministic tests avoiding the period factor for a **fixed** integral class. Theorem 5 also uses the full Poisson operator of Paper XIV, Part C. In Theorem 5 here we choose one list for a full band. It can differ from the list for an individual length.

For the real step compare conditional gradient methods with approximate linear optimization [5]. A related reconstruction problem on the Boolean cube uses randomized recovery of a bounded function with approximately prescribed low-degree correlations [10]. Here we use exact histograms of rounded additive scores to evaluate rational moments on mixed residue and time coordinates. The integer correction then produces actual signs.

## Part A. Verifying a description

**Theorem 1.** At any positive length $n$, the records below admit a deterministic check of the represented polynomial modulo any given monic product of cyclotomic polynomials of degree $d'>0$. The bit cost is polynomial in the record size of §1, $\log(2n)$ and $d'$. In particular one can certify exact order $k$, check the symmetry requirement and obtain the complete power sums through degree $k$ on each residue class modulo $s$ at additional cost polynomial in $s,k$ and the same parameters. For fixed records with polynomially bounded progression strides, each sign is computable by a nonuniform polynomial-size constant-depth majority circuit.

### 1. Format

Use consecutive disjoint cells partitioning $[0,n)$, or the left half for prescribed reversal at even $n$. All endpoints are integers. There are two types.

* **Periodic.** Give an explicit nonempty list of signs and repeat it using absolute indices. There may be overrides on disjoint finite arithmetic progressions wholly inside the cell. Each override is a constant sign. Singletons are allowed.
* **Product.** Give pairwise coprime integers $q_i\ge2$ of product $R$, with the empty product allowed. A label $a$ consists of digits $0\le a_i<q_i$. Write
$$
     d_i(x)=(R/q_i)\big((R/q_i)^{-1}x\bmod q_i\big),\qquad
     u(a)=\sum_i d_i(a_i).                                     \tag{1}
$$
In each inverse use modulus $q_i$. The sum $u$ is kept as an integer, without reducing modulo $R$. Give disjoint intervals of nonnegative integer run indices $j$. For each interval prescribe a table of integer scores $u_0,u_i(x)$ and a sign to use at zero. At **all** the sites $jR+u(a)$, over every label for each $j$ of this interval, take the sign of
$$
                       u_0+\sum_i u_i(a_i).                    \tag{2}
$$
Require these sites to lie inside the cell. Use $+1$ on every gap. Negating the scores and the tie sign negates the table.

At the end allow at most four explicitly indexed changes to prescribed signs, first checking that the indices are distinct. With prescribed reversal supply the sign $\sigma$, require these changes on the independent side and reflect after making them. Without folding, to certify exclusion of both reflections give indices of an equal and an unequal mirror pair. Check the length and the requested convention. In particular a folded record for prescribed reflection at order $k$ must have $\sigma=(-1)^k$.

Count all digit moduli and absolute scores by value, equivalently in unary. Counts, strides, endpoints and indices may use ordinary binary encoding. This size measure matters for the convolution below.

**Example.** In one cell of length 12 repeat $(+,-,-,+)$, replacing the signs on $\{8,11\}$ by $-$ and on $\{9,10\}$ by $+$. The word has power sums $(0,0,4)$ through degree two. The pair starting at 4 agrees and the pair starting at 0 disagrees. This is the small order-two record in the verification program.

### 2. Verification and original-site totals

First check the syntax, signs, partition, sizes, bounds and coprimality. For two arithmetic progressions solve their congruences by the gcd test and check whether the resulting residue class meets the intersection of their finite ranges. For product cells the extreme displacements are zero and $\sum_i(R-R/q_i)$. Different labels give different residues of $u$ modulo $R$. Given a site $t$, recover $a_i=t\bmod q_i$. The only possible run index is $(t-u(a))/R$. Thus the prescriptions are disjoint, and the default covers every remaining site. Evaluate the final changes and mirror checks by direct queries.

For the given product $C$ of degree $d'$, compute the polynomial of all the signs modulo $C$. On periodic cells take geometric sums over residue progressions and subtract the old values on the override progressions. Their old values repeat in at most one given period. Add the new signs by geometric sums. On product cells begin with the default word. For each run interval the histogram for digit $i$ at score $t$ is
$$
                 \sum_{x:u_i(x)=t} X^{d_i(x)}\pmod C .
$$
Convolve these arrays indexed by score in the quotient ring, then shift the score index by the constant. The sum weighted by sign minus one gives the per-run change from default, before multiplying by the run interval's geometric sum in $X^R$. Compute final changes by literal monomials. For reflection add the signed image under inversion times $X^{n-1}$. Inversion is integral and well defined since each cyclotomic factor has constant term $\pm1$ and is reciprocal up to sign.

**Power bounds.** In a quotient by a degree-$r$ monic cyclotomic product the coordinates of $X^i$ for $0\le i<j$ in the power basis are bounded by $r2^r(j+r)^r$. Indeed the coordinate sequences start with the standard basis vectors and satisfy the monic recurrence. In the generating functions the common denominator is the reversed polynomial. Each numerator has degree below $r$ and coefficients bounded by $2^r$. The coefficient of order $i$ in the inverse denominator is bounded by $\binom{i+r-1}{r-1}$ since all roots have modulus one. Negative powers satisfy the same bit estimate up to the integral change of basis to inverse powers, obtained by applying the recurrence $r$ times. Thus binary powering and doubling of sums cost polynomial bit time. The score ranges have polynomial size. The bit lengths of exponents and multiplicities in partial histograms are polynomial since there are at most $R$ labels, $\log R=\sum_i\log q_i$, and the runs have binary endpoints. Products of the reduced polynomials also have polynomial bit length before reduction.

Take $C=(X^s-1)^{k+1}$. Changing a polynomial by a multiple of $C$ preserves the first $k+1$ Taylor readings at every $s$th root. Multiplying the $j$th readings by the corresponding root to power $j$ and applying Fourier inversion gives the residue sums of the binomial moments. Ordinary powers follow by triangular change of basis. Equivalently, store the vectors of ordinary moments directly. On multiplication add residue indices modulo $s$ and use $(i+j)^r=\sum_{v=0}^r\binom rv i^v j^{r-v}$ to combine each pair of vectors. This is the computation in the verifier. These are complete class sums within the word. Intersecting a product cell with an arbitrary physical prefix can break the run structure.

At $s=1$ the first $k$ sums must vanish and the next must be nonzero for exact order $k$. The check requires neither a lower bound on $n$ nor the data used to produce the word.

### 3. Constant-depth evaluation

A fixed record also gives a polynomial-size **constant-depth majority circuit** on the binary digits of the requested index. This is a nonuniform statement about random access to a specified word. Basic NOT, AND and OR are allowed, or simulated with majority and constants.

For any of the small digit moduli, explicit pattern periods or the polynomial override strides, a binary number modulo the constant can be computed by summing input bits with weights equal to the residues of their powers of two. The sum is polynomially bounded. Use a threshold for each possible value by duplicating wires with the indicated multiplicities, taking two neighboring comparisons for equality and an OR over the desired labels. This also evaluates scores by offsetting negatives and selecting the one entry for each digit. The CRT displacement $u(a)$ is a sum of polynomially many **binary constants** selected by these labels. To compare $i-u(a)$ to any run endpoint times $R$ only iterated addition and comparison are needed.

Explicitly, for addition of $m$ binary words choose base $B_0=2^b>2m$ with $B_0\le4m+2$ for $m\ge1$. Sum the individual blocks into polynomial-size counts, testing all values by thresholds. Write each local sum as $B_0 h+l$, $0\le l<B_0$. Shift the high parts one position and add to the low parts. Now just two strings remain. A carry occurs at a position if their block sum is at least $B_0$, or at some lower position it was at least $B_0$ and all intervening sums were $B_0-1$. Unbounded AND and OR over positions implement this rule. The final block values and lexicographic comparisons have constant-depth circuits by the same small-value tests. Thus all run and cell membership tests, including mirror subtraction by ordinary complement and increment, take constant depth. Select the indicated output. The general record language permits large strides. For this circuit assertion use the polynomial strides supplied by Part C, or encode the strides in unary also. The record is fixed in the circuit. Generating it uniformly from the length alone is a separate problem.

## Part B. Moment tests on a product

### 1. Product and coordinates

We seek a small real function with specified averages. A direct linear program over a period can require more variables than any fixed power of the logarithm of the length. The test here instead optimizes over signs of sums of functions of one digit, using the score convolution of Part A with counts in place of monomials.

Let $D\ge2$ bound both the degree of a cyclotomic product and the orders of the roots involved. Use any set of prime powers $s>1$ from the product with multiplicities $m_s$, as well as order one of multiplicity $m_1$ (possibly zero). Use $R$ for the least common multiple of the selected prime powers, one for an empty list. Write $q_i$ for the maximal powers, one per selected prime. Identify a residue with its label by the Chinese remainder theorem (CRT). Take independent uniform $y\in[0,1]$ and $a\bmod R$, so the coordinates $a_i\bmod q_i$ are independent. Write $P_j(y)=L_j(2y-1)$ for the shifted Legendre polynomial with $P_j(1)=1$. Here $L_j$ is the usual Legendre polynomial. We use $|P_j|\le1$ on $[0,1]$ and orthogonality with squared norms $1/(2j+1)$ [3].

The target is the vector of averages of a real function $f$ against $z^a P_j(y)$ at primitive $s$th roots $z$, $0\le j<m_s$, using 1 for the ordinary root. For rational arithmetic at $s=p^l$ take the $s$ entries of
$$
      v_{s,j}(y,a)=P_j(y)\Pi_s e_{a\bmod s},\qquad
       (\Pi_s u)_b=u_b-p^{-1}\sum_{c\equiv b\bmod s/p}u_c,       \tag{1}
$$
where $e$ denotes a unit vector. Use just $P_j$ for order one. In this rational representation each target block $b_{s,j}$ is a rational vector in $\operatorname{im}\Pi_s$. Reject a target outside this space. The primitive evaluations are $\sum_b z^b b_{s,j,b}$. In the reverse direction reduce a rational polynomial giving the evaluations modulo $X^s-1$ and apply $\Pi_s$. This loses precisely the nonprimitive frequencies by geometric summation. The vector $v$ has dimension at most $2D$, since $s/\varphi(s)\le2$. Each entry is bounded by one with derivative at most $2D^2$ by Markov's inequality [4].

Let $\mathcal H$ denote the product of these image spaces. The Gram matrix, $\Sigma=\mathbb E vv^t$, has blocks $\Pi_s/[s(2j+1)]$ including $\Pi_1=1$. Indeed the distinct primitive frequency spaces are orthogonal, as are the polynomial degrees. The inverse on $\mathcal H$ has norm at most $2D^2$. Thus an error vector in $\mathcal H$ of Euclidean norm $e$ can be corrected by a linear combination of the entries of $v$ with sup norm at most $4D^3e$. The coefficients are rational for a rational error vector. All assertions about rational vectors allow rational endpoints and integrals of the time polynomials.

### 2. Approximation theorem

**Theorem 2.** Given rational $0<\delta\le1$ and target $b\in\mathcal H$, there is a deterministic polynomial-time test that accepts whenever some $f$ of norm at most $1-\delta$ has that vector, and accepts only when one of norm at most $1-\delta/2$ does. The bit cost is polynomial in $D,1/\delta$ and input bit sizes. The conclusion is a promise test, with freedom between these two cutoffs. A finite infimum is attained since the moment map is weak-star continuous and the unit ball is weak-star compact.

We give a more precise output. One may discard rational time intervals of total length at most $\delta/(100D^4)$. On a pass, for any rational $0<\varepsilon\le\delta/(32D^3)$ chosen at the outset one gets a function zero on the discarded cells, of norm at most $1-3\delta/4$ and moment error at most $\varepsilon$. It is a convex combination of polynomially many tables. On each cell in any one table the value is a common amplitude times the sign, with a fixed tie rule, of
$$
                      u_0+\sum_i u_i(a_i)                       \tag{2}
$$
with all scores **polynomially bounded integers**. The cells can have any additional polynomially many rational breakpoints, and maximum width $\beta>0$ as prescribed, also rational. The cost and output bounds now include $1/\varepsilon,1/\beta$ and the endpoints. Exact correction on the complement, if wanted, uses the Gram matrix there. The change to $\Sigma$ has norm at most $2D$ times the discarded length, so the inverse norm on $\mathcal H$ is at most $4D^2$. The correcting sup norm is at most $8D^3\varepsilon$. In particular accepting this output proves the required soundness.

**Proof.** One may reject if $\|b\|>\sqrt{2D}$. Partition the remaining intervals into cells of length at most $\min(\beta,\varepsilon/(100D^3))$. Start from any promised representative, setting its values on discarded intervals to zero. This costs at most $\sqrt{2D}\delta/(100D^4)$ in moment norm. Correct with the remaining Gram matrix, at cost at most $8D^3\sqrt{2D}\delta/(100D^4)\le\delta/4$. Average on each cell separately for each residue. This costs less than $\varepsilon/8$ by the entry derivative bound and does not increase the sup. Thus the convex set of moment vectors of cell tables of cap $c=1-3\delta/4$ comes within $\varepsilon/8$ of $b$. Only the proof uses this unknown feasible table.

Use a conditional gradient step with approximate linear optimization on that convex set [5]. For the current point $x$ and $w=b-x$, maximize $\langle w,x'\rangle$ by using on each cell $c$ times the sign of $\langle w,\overline v(a)\rangle$, where the bar denotes the exact time-cell average. This scalar is the sum of functions of single coordinates, plus a constant. Round each of these at most $D+1$ summands independently to the nearest multiple of
$$
                        \Delta=\varepsilon^2/(512(D+1)).
$$
The loss in the objective is at most $(D+1)\Delta$, since a wrong sign costs at most twice the rounding error. Each integer score after scaling is polynomially bounded, by $\|w\|\le2\sqrt{2D}$ and the bound on $v$. To get the moment vector $x'$ of this actual signed table, convolve the histograms of the individual scores, shifting initially by the constant. To obtain a conditional sum, fix one coordinate to each value and convolve over the others. This computes (1) exactly using integer counts of bit length $O(1+\log R)$, as every block involves at most one coordinate. Retain the tables and the common cell partition.

Start at $x=0$ and accept on $\|b-x\|\le\varepsilon$. Otherwise replace $x$ by $(1-\lambda)x+\lambda x'$ with $\lambda=\varepsilon^2/(32D)$. On a promised instance
$$
 \langle w,x'-x\rangle\ge\|w\|^2-\|w\|\varepsilon/8-\varepsilon^2/512
                                  \ge 3\varepsilon^2/4.
$$
Since $\|x'-x\|^2\le8D$, the squared distance decreases by at least $\lambda\varepsilon^2$. More than $2D/(\lambda\varepsilon^2)$ such steps are impossible. Reject upon exhaustion. On the retained cells the initial zero table is a balanced mixture of the two constant signs. A common denominator for all cell integrals, $c$ and the uniform count ratios has polynomial bit length. Each step uses at most another factor equal to the denominator of $1-\lambda$ or $\lambda$ in the common denominator for $x$, so rational bit costs stay polynomial. This proves the claims.

### 3. Reversal

For even $n$ and a symmetric or antisymmetric target, reflection on the product sends $(y,a)$ to $(1-y,n-1-a)$ and multiplies the function by $\sigma=\pm1$. This acts orthogonally on (1). When $b$ is invariant and the deleted cells are paired one can average the two outputs without increasing error. Use a partition closed under this operation and cut at $1/2$. Reflected score tables are still of form (2), since subtracting a label from $n-1$ permutes each digit separately.

## Part C. Correcting a total discrepancy

The correcting sites in Paper XII, Part C, handle small errors after rounding a real solution. Here a discrepancy may be much larger, and it may be known only as a total. We group many copies of each correction on disjoint arithmetic progressions to obtain the overrides of Part A.

### 1. Input and output

Take $L=\sum_{a=0}^d L_a X^a$ of degree $d\ge1$, $L_0=1$, $L(1)=0$, $L_a\in\{0,\pm1\}$. Use the monic gcd and write
$$
     F=\gcd_{1\le b\le d+1}L(X^b),\qquad r=\deg F,\qquad V_i=X^i\bmod F .
$$
Every root of $F$ has order at most $d$, since among the first $d+1$ powers two coincide. For order $s$ the multiplicity in $F$ is the minimum over all powers of that root of the multiplicity in $L$. Thus every $L(X^b)$ with nonzero integral $b$ annihilates the columns, including negative $b$ in the Laurent ring. The matrix of a shift is unimodular and reversal is defined on the quotient. Use ordinary signs or prescribed reversal with $\sigma=\pm1$ at even length $n$. Let $N$ be $n$ or $n/2$ respectively, the independent side. For the latter write $\mathcal R$ for $X^{n-1}$ times inversion and $T=1+\sigma\mathcal R$, so $T$ extends the independent side by signed reversal. Otherwise $T=1$. Take integers $n,D$ with $D\ge\max(2,d)$ and rational $\delta$. Put
$$
 \begin{gathered}
  H=100(D+2+\lceil\log_2(2n)\rceil),\quad 0<\delta\le1,\quad \delta n\ge H^{150},\\
  W=\lfloor\delta n/H^{40}\rfloor,\quad C=\lfloor\delta n/H^{85}\rfloor .
 \end{gathered}
$$

**Theorem 3.** One can reserve at most $H^9$ integer intervals of radius $W$ clipped to the independent side. Inside them some sites are designated as variable. All these choices depend only on $L,D,n,\delta$ and the convention. At most four specified sites on the independent side can be excluded beforehand. Every site is paired with its mirror in reflection.

Let $S$ have prescribed signs elsewhere and zeros exactly at the variable sites, respecting any reflection. Let $a$ be a desired remainder at $F$ with an odd integral lift in the same convention, meaning a polynomial with odd coefficients at all $n$ sites and the required symmetry. Suppose
$$
           a-S\bmod F =\sum_{0\le i<n} t_i V_i,\qquad
                  \sum|t_i|\le \delta n/H^{100}                \tag{1}
$$
for some real numbers, identifying a polynomial with its remainder in this formula. Then one can set the variable signs to obtain $a$. Given $a$ and the **total** of $S$ modulo $F$, the reserve and all changes as a polynomial-size list of constant-sign progressions are computable deterministically in polynomial bit time in $D,\log(2n)$ and input bits. There is no need to supply the $t_i$, the lift itself, any arbitrary cut of $S$, or a table of its signs. Obtaining the old signs outside the reserve is a separate task.

### 2. Scales and placement

Use the scales of Paper XII, Part C §§1–2, at independent length $N$. Take a prime $d<q\le2d$, taking $q=2$ for $d=1$, and put $N_0=32(d+1)^6$, $M=qN_0+1$, $U=\lfloor\log_q((N-1)/N_0)\rfloor$. For $0\le u\le U$ use anchors $j=i q^u$ for $0\le i<M_u$, $M_u=M$ except $M_U=1+\lfloor(N-1)/q^U\rfloor$. Each occurrence is separate. There are fewer than $H^9$ occurrences, $M\le H^8$. Take the radius-$W$ interval at each $j$ clipped to the independent side. For this occurrence choose the direction of a longer side $\epsilon=\pm1$ with $W$ sites available.

For that occurrence choose **one** integer $b$ in $[W/(3d),W/(2d)]$. The variable sites for the occurrence are
$$
                      j+\epsilon a(b+l),\qquad
  1\le a\le d,\quad L_a\ne0,\quad 0\le l<2C .                   \tag{2}
$$
The enclosing integer intervals for distinct $a$ are disjoint since $b>2dC$, and all lie within the chosen radius. Keep all enclosing intervals disjoint also across occurrences and avoid the specified sites. Indeed each earlier interval of length at most $2d C+1$ excludes at most $5d C+4$ possible integers $b$ for a fixed $a$, by projecting the overlap inequalities. There are at most $dH^9+4$ earlier intervals and points. Thus even summing over $a$ fewer than $W/(7d)$ choices are excluded. This gives a deterministic rule by merging integer ranges and choosing the smallest permitted $b$. The number of operations is polynomial even when $C$ is exponential.

For a fixed $l$ use signs $-L_a$ on the corresponding copy. Its contribution on the independent side is $V_j$, by the dilation identity. Reversing all these signs yields $-V_j$. The all-ones sum over the copies therefore vanishes modulo two on the independent side. Knowing any integer $c_j$ with $|c_j|\le C$, one gets contribution $2c_j V_j$ by using the first $C+c_j$ copies positively and the rest negatively. For each $a$ with $L_a\ne0$ this gives at most two constant-sign progressions. Discard empty ones and reverse the indexing when $\epsilon=-1$. Membership, $a$ and $l$ can all be determined using the enclosing intervals and integer divisions.

### 3. Converting the residual to integral anchor counts

Let $v=(a-S)/2$ in the quotient. It belongs to $T\mathbb Z^r$. Indeed use the odd lift on the independent side and the fact just proved about the reserved copies, then the integral basis of the first $r$ consecutive columns. In the ordinary case take $v_0=v$. In reflection first choose any integer $h$ with $Th=v$ by integer linear algebra. Averaging the real representation for $v$ with its signed reversal and taking its first half gives a real $w$ with $Tw=v$ represented on $[0,N)$ at mass at most $\delta n/H^{100}$. To see that an integer $v_0$ with the same property up to $O(d^2)$ exists, round the coordinates of $(w-h)/2$ in the basis $V_{N-r},\ldots,V_{N-1}$ to integers, getting $c$. Then
$$
              v_0=h+(1-\sigma\mathcal R)c,\qquad Tv_0=v.
$$
The error from $w$ lies on at most $2r$ consecutive sites about the middle with coefficients bounded by $1/2$. Sites just across the middle can be expressed on $[0,N)$ by a single negative stride $-(r+1)$ using the relation. This increases the mass by at most $2rd$. To **compute** $c$ without the given $w$, find a rational $w$ with $Tw=v$ on the top-scale anchors with mass at most $2r\delta n/H^{100}$. Paper XII, Part C §2.2, represents every site on the last scale with mass at most $2r$. Applied to the original real $w$ this gives feasibility, so a rational linear program finds such a vector. Use the same rounding. Hence in either case $v_0$ has some real representation on $[0,N)$ with mass at most
$$
                  2r\delta n/H^{100}+2rd+r .
$$

For $1\le u\le U$, round the real coordinates of $v_0$ independently in the basis of the first $r$ anchors at scale $u$, obtaining $v_u$. These approximations all use $v_0$. For $0\le u<U$, the difference $v_u-v_{u+1}$ belongs to the integer image at scale $u$ and has a real representation there of mass at most $r$ by subtraction of rounding errors, since the next basis is contained in the present scale. At $u=0$ the initial vector is integral and has zero rounding error. The final $v_U$ lies in its integer image and has a real representation at the top scale of mass at most
$$
                    2r(2r\delta n/H^{100}+2rd+r)+r             \tag{3}
$$
by the same sampling bound. The same estimate works when $U=0$. Given integer image membership the initial $r$ columns provide an integral representation by the monic recurrence along that scale. The dilation permutes root sets and preserves multiplicities because $q$ exceeds every root order. Thus these $r$ columns are independent as well. By Paper XII, Part C §2.1, the real kernel is spanned by local relations of coefficient height one. Given a real representation from a rational linear program or the errors above, write the difference from the integral one on an independent subset of these relations. Rounding the multipliers and subtracting the resulting integral combination from the integral representation increases the needed coefficient bound over the real one by at most $M$. The bound (3) plus $M$ is below $C$ by the choice of powers of $H$. Telescoping therefore gives $v_0=\sum c_j V_j$ with the required limits for each anchor occurrence. Apply §2 to get total change $2Tv_0$.

Every matrix calculation uses only polynomially many columns of polynomial bit length by the recurrence bound in Part A §2. For the integer system in $h$ use the power basis and reflection. Integer linear algebra gives a solution of polynomial bit length [6]. All the linear programs above are on polynomial-size arrays with rational data [7]. The estimates account for the difference between rounding a dilated basis and solving in its integral image. Invertibility of the dilation over the integers is not needed.

## Part D. Constructing the record

### 1. Statement

Use $B=\prod_s\Phi_s^{m_s}$ with root orders one and prime powers, $m_1=k\ge1$. Suppose $B$ divides the gcd $F$ of Part C, with $Y^{k+1}\mid F$, $Y=X-1$. Use $D$ bounding $d=\deg L$, 2, the degree of $B$ and all its root orders. All root orders of $F$ are at most $d$. Take a target $a$ modulo $B$ with zero ordinary readings through degree $k-1$ and an odd integral lift of length $n$ in the given convention. Use either no symmetry requirement or reversal of sign $\sigma=(-1)^k$ with even length. Test for the lift by subtracting the all-one center, or the signed extension of a positive first half in reflection, then solving for even changes using the first $\deg B$ columns. Here and below (1) ensures that these columns fit. In reflection use folded columns. These generate all the others integrally by the monic recurrence and reciprocity, as in Paper XII, Part D §4.

At a primitive $s$th root $z$ use the readings of the actual remainder $a$ against $z^i P_j((i+1/2)/n)$, summed and divided by $n$, $0\le j<m_s$, with $P_j$ as in Part B. They are determined by the remainder, including under reversal. Let $R$ be the least common multiple of a selection of prime powers in $B$, including **all** powers with nonzero readings. The empty selection has $R=1$. The real price is the minimum sup norm for the averages in Part B using just order one and every power of $B$ dividing $R$. Take rational $0<\delta\le1$. Use $H$ from Part C. For the arithmetic cost from Paper XII, Part D (1), put $m_s=0$ at absent indices. For $s\ne t$ call $t$ a neighbor of $s$ if one index is the other times $p^i$ for a prime $p$ and $i\ge1$. With the corresponding $p$ for each such $t$, put
$$
 \begin{gathered}
 K_s(B)=\prod_{t\ \mathrm{neighbor\ of}\ s}
          p^{\lceil m_t\min(1,\varphi(t)/\varphi(s))\rceil},\\
 A=\max\left(1,\max_{1\le s\le D}
        s^{m_s+1}(6\max(1,m_s)/n)^{m_s}K_s(B)\right).
 \end{gathered}
$$
In the product it suffices to include $t$ with $m_t>0$. Suppose
$$
          n\delta \ \ge\ H^{150} A,\qquad
          n\delta^2\ \ge\ H^{340} R .                           \tag{1}
$$

**Theorem 4.** There is a deterministic test accepting every input with real price at most $1-\delta$, and only inputs of price at most $1-\delta/2$. Every accepted input has a length-$n$ word of signs representing $a$ at $B$, of exact order $k$, with the prescribed reflection or, in the unrestricted case, neither reflection. The algorithm produces a record for one such word of size polynomial in $D,\log(2n),1/\delta$, with strides at most $d$. Testing, constructing the record and reading any one sign take deterministic polynomial bit time in those parameters and the input bit sizes, with $L$ supplied. There is no factor $R$ in the cost.

The first inequality in (1) pays for adding multiplicities at the roots. The second pays for incomplete periods at cell boundaries. We compute totals over the complete runs and use Part C to correct the error integrally.

### 2. Exterior signs

Take the reserved intervals of Part C. In the unrestricted case exclude the sites $0,1,n-2,n-1$ from the variable sites, prescribing $+,+,-,+$ there to break both reflections. In the product calculation delete the real time intervals made of the reserved site cells $[i/n,(i+1)/n)$, including the mirror if appropriate. Their total length is at most $2H^9(2W+1)/n\le\delta/(100D^4)$. Use
$$
                 \varepsilon=\delta/H^{125},\qquad
                 \beta=\delta/H^{128}.
$$
Apply Theorem 2, returning the approximate score tables before the Gram correction. Use paired breakpoints and symmetrize the approximate function when required. Choose the cells on the grid of width $1/n$, subdividing each remaining interval into pieces of $\lfloor\beta n\rfloor$ sites with a possible shorter last piece, on the independent side if folded. This meets the mesh requirement and uses at most $H^{130}/\delta$ cells. A rejection terminates the algorithm.

On each retained cell the combination can be compressed to at most $2D+1$ tables preserving the cell's vector of averages against $v$, by affine elimination in dimension $\le2D$. For rational computation one may take a vertex of the simplex with this vector as equality constraints. Use the actual rational cell averages. The zero table, if present, and every amplitude times a sign are mixtures of a sign and its negative. Thus there are at most $4D+2$ tables with values exactly $\pm1$, each depending on the sign of a bounded additive score, with a fixed tie convention. In reflection use this on the left and reflect the output. The product error norm is at most $\varepsilon$.

Fix one cell $[l,h)$ in integer site indices. Write $a_i\bmod q_i$ for the digits in Part B. Here and through the cell estimate $a$ denotes the residue label. Use the displacements $d_i,u$ of Part A (1) and write $M$ for the number of digits. Thus $0\le u(a)\le MR$, with distinct residue labels giving distinct residues of $u$ modulo $R$. Use all the sites
$$
       jR+u(a),\qquad jR\ge l,\quad jR+MR<h .                    \tag{2}
$$
This is also valid for $M=0,R=1$. The used positions are distinct and in the cell. At most $(M+2)R$ sites of the cell are missed. Fill the missing sites with $+1$. Divide the consecutive $j$ into consecutive runs for the tables, using their convex weights and flooring the cumulative ends. For each such run use the indicated table on all labels.

For an active root the phase is $z^{u(a)}=z^a$. After freezing $P_j$ at one point of the cell, rounding the numbers of whole periods and omitting the boundary costs at most $(2(M+2)+2(4D+2))R$ in the **unnormalized** sum per reading. Here and below a polynomial degree index on $P$ is unrelated to the run index. Unfreezing costs at most $4D^2\beta$ times cell length. At a required root of order not dividing $R$, the corresponding target is zero. For each label, summing the frozen phase along a run gives absolute value at most $D$, since $z^R$ is a nonidentity root of order at most $D$. This costs at most $((M+2)+(4D+2)D)R$ per cell, plus the same unfreezing allowance. The mirror obeys the same bounds, since the reflected cell has phase $z^{n-1-i}$ and the polynomials have their usual reflection parity. The initial error in any selected complex reading from the product calculation is at most $\sqrt D\varepsilon$ by Part B (1).

**Query and total.** This is a product cell of Part A with run intervals as in (2). Apply Part A §2 to read any sign and compute the total modulo $F$. This uses the displacements before reduction. Replacing $u$ by $u\bmod R$ would introduce a comparison involving all digits into the convolution.

### 3. Fixed sites inside the reserve

Use zero on each designated variable site. For the other sites of the reserved intervals on the independent side take the least power of two $p_0>2D^2$ and the pattern $(-1)^{\lfloor 2i/p_0\rfloor}$. For its total take the union of the reserved intervals first, then subtract the disjoint progressions of Part C (2). On each arithmetic progression of stride $a$ in absolute value, $1\le a\le d$ (including unit stride), this pattern has period $e=p_0/\gcd(p_0,a)$ and reverses sign after $e/2$ steps. Multiplying by $z^i$ for any root of $B$ gives a sequence of period at most $D p_0$ and **zero** mean. Indeed $e/2$ is a power of two greater than $D$, so multiplying the half-shift by the odd part of the order of $z$ leaves the phase unchanged and still reverses the pattern. With the polynomial weight, the absolute sum on any number of sites is at most
$$
                   4D p_0(1+2D^2)
$$
by partial summation of the centered part. There are fewer than $H^{12}$ such intervals and progressions, including reflected contributions, each family of total length at most $n$. Geometric sums at step $a p_0$ give the exact total modulo $F$. Queries and overrides at the prescribed sites of §2 are immediate. Overriding four sites changes any reading by at most $8/n$.

These rules define the entire preliminary polynomial $S$, zero exactly at the variable sites. By (1) and the displayed bounds the normalized error in every reading at $B$ is at most $\delta/H^{120}$. Indeed the cell errors are bounded by
$$
 \sqrt D\varepsilon + 4D^2\beta +
           H^{130}\delta^{-1}(20D^2)R/n ,
$$
and the additional normalized error is at most $H^{12}\,4Dp_0(1+2D^2)/n+8/n$. All estimates apply to the real function induced by the preliminary coefficients even though some signs are already at the boundary of the cube.

### 4. Integer correction

The normalized discrete Gram matrix of the reading rows on all $n$ sites differs entrywise from the diagonal $1/(2j+1)$ by at most $20D^4/n$. This follows from the derivative bound on products and geometric partial sums of size at most $D^2$ for distinct roots, including the ordinary one. Thus there is a correction to $S$ of sup norm at most $4D^2\delta/H^{120}$ giving $a$ modulo $B$. In reflection average with signed reversal. Equivalently compute the minimum Euclidean norm correction by the rational power-basis matrix $V$ of columns modulo $B$ as $V^t(VV^t)^{-1}(a-VS)$. The row spaces agree by Hermite interpolation and the minimum-norm correction is the Gram correction just bounded, invariant when required. To compute its total at $F$ form the matrices
$$
               VV^t,\qquad \sum_{i<n} V_i^F(V_i^B)^t ,
$$
where $V_i^J$ is the power column of $X^i\bmod J$. Each vectorized sum is a geometric sum of powers of the tensor product of two companion matrices applied to the initial tensor. Binary doubling and Part A §2 give polynomial bit cost. This computation uses only the total $VS$ of $S$ at $B$, obtained by reduction from $F$. No sup-norm slack for $S$ has been assumed.

Now apply Paper XII, Part D §2, with $n\ge100D^7$ by (1), to this real representative and the odd lift. It extends them to a common remainder $a'$ modulo $F$, at additional real mass at most $4D^9 A$, preserving $B$ and making the coefficient of degree $k$ at one nonzero. Use the current total at $F$ of the real input, updated after each change, to aim the next Taylor coefficient. The bounds there are absolute costs of the changes, independent of the starting sup norm. Their rational computation, and that of the initial odd lift image by the first columns, is in Paper XII, Part D §4. In particular no prefix of the preliminary polynomial is queried. By (1) the two correction masses together are at most $\delta n/H^{100}$. We now have Part C (1) for the odd-liftable target $a'$ at $F$. Theorem 3 sets all the remaining signs, preserves the prescribed sites and uses just the computed total.

For the reserve take its connected components and the short square wave as periodic cells. Each progression of Part C (2) gives at most two overrides inside a single component, with absolute stride at most $d$. Use the four prescribed endpoint signs as final changes when excluding both reflections. Together with the product cells this is the promised record. The score magnitudes are bounded by the rounding grid of Theorem 2. Only the run endpoints and progression counts survive from the mixture weights and integer corrections. Hence the record size is independent of the bit length of the initial target. Fixed tie rules, linear programming algorithms and orderings give the same word across separate queries.

### 5. Arithmetic input at a prescribed length

Here and in Part G use the following data from Paper XIV, Part B §§1–4. Put $h=\log n\ge\frac12\sqrt{k\ell}$, $\ell=\log(2k)$, $T=2^{\nu_2(n)}$. For a width $w$ to be specified take the prime powers $s=p^i>1$ with
$$
 c_s=k\log p/\varphi(s),\quad S=\{s:c_s\ge h-w\},\quad
 b_s=\max\{0\le j\le k:n^j/j!<e^{c_s}\},\quad m_s=b_s+1.
$$
Write $P_E=Y^k\prod_{s\in E}\Phi_s^{b_s}$ and $V_E=\prod_{s\in E}\Phi_s$. Require the necessary divisibilities
$$
                      T>k,\qquad P_S\mid U_n\pmod2.                \tag{3}
$$
Call the powers of one prime in $S$ a chain. Retain an odd chain exactly when its last power does **not** divide $n$. Keep the dyadic chain, with the option to omit it if $T\ge1+k+\sum_{s\in S,\ s\text{ dyadic}}m_s\varphi(s)$. For the retained set $E$ put $P=P_E$, $V=V_E$, $R=\operatorname{lcm}E$. Use one integral class $G$ modulo $V$ satisfying
$$
 G\equiv U_n/P\pmod{2,V},\qquad
 G=X^{n-1-\deg P}G(1/X)\pmod V.                               \tag{4}
$$
Divide first in characteristic two. Require the second identity only for prescribed reflection. The empty set gives $V=R=1$ and the unique class modulo one. In general $G$ is one polynomial, so its values on different powers of a prime must be compatible.

Let $\mathcal R_k(n;G)$ be the minimum sup norm for the averages of Part B, with ordinary readings zero through degree $k-1$ and, at primitive roots $z$ of orders $s\in E$, readings zero below $j=b_s$ and equal there to
$$
              \binom{2j}{j} j!\,z^j (PG)^{[j]}(z)/n^{j+1}.       \tag{5}
$$
These are precisely the midpoint readings of §1 at the retained powers. All lower readings vanish, so shifting from $i/n$ to $(i+1/2)/n$ does not change the top one. The leading coefficient of $P_j$ is $\binom{2j}{j}$. One may compute the targets by reducing the scaled Taylor polynomials and projecting as in Part B (1). In prescribed reflection the data are invariant because $P$ has reversal sign $(-1)^k$ and $G$ has the required grade.

Set $B=P_S V_S$ and $a=P_S G'$ at $B$, taking $G'=G/(P_S/P)$ modulo $V$ and zero on the omitted chains modulo their simple factors. As proved in Paper XIV, Part B §4, the denominator is a unit on the retained chains and an odd lift of $a$ exists, also in prescribed reflection. The argument uses coprimality between different prime chains and the extra binary multiplicities on omitted chains. All omitted readings are zero. Thus $a$ retains $PG$ modulo $PV$. With integer widths in units of $\ell$ the lists can be computed by integer comparisons after powering to $\varphi(s)$. It suffices eventually to check powers through $(2k)^2$ by Paper XIV, Part B §2.

### 6. A short record from one class

**Corollary.** Fix an integer $C_0\ge1$, take $\delta=(2k)^{-C_0}$ and $w=(C_0+10000)\ell$. For all sufficiently large $k$ under (3), a deterministic polynomial-time test for a supplied class (4) accepts whenever $\mathcal R_k(n;G)\le1-\delta$. Acceptance implies $\mathcal R_k(n;G)\le1-\delta/2$ and the existence of a short record of exact order $k$ with remainder $PG$ modulo $PV$, with the reflection requirement of Theorem 4. The record has size polynomial in $k,\log(2n)$. Given also a single checkable relation of degree at most $(2k)^{16}$ depending only on $k$, the algorithm constructs the record. The time bounds include the input bit sizes.

**Proof.** For large $k$ choose two distinct binary polynomials with the same remainder modulo $\prod_{s\le(2k)^2}\Phi_s^{k+1}$ and degree at most $(2k)^{16}$. Indeed the modulus degree $r_*$ is at most $(2k)^5$, and the $2^{r_*^3}$ binary words of length $r_*^3$ have at most $\exp(O(r_*^2\log(2r_*)))$ different remainders by Part A §2. Normalize their difference by removing initial zeros and choosing the sign for constant term one. Every nonzero dilation of this relation still vanishes to order at least $k+1$ at every root in the product. Raising such a root to a nonzero integer power takes its order to a divisor, and the power map has nonzero derivative there. This gives $B\mid F$ and $Y^{k+1}\mid F$ with the normalized difference as $L$. This auxiliary input can be checked directly.

Take $D=(2k)^{16}$. The price estimate in Paper XIV, Part B §5, gives $A\le (2k)^{100}n e^{-w}$, with this same bound on the indices in place of the $D_0$ there. Indeed prime powers outside $S$ cost at most an extra $6\log D$ beyond $\log n-w$, while in-list, mixed and ordinary indices satisfy the stronger bounds given there. For $\log n\le(2k)^2$, (1) follows since $H\le(2k)^{17}$ eventually, $\log R=O_{C_0}(\log^2(2k))$ and $\log n\gg\sqrt{k\log(2k)}$. For larger $\log n$ the set $S$ is empty, $R=1$ and the price is at most $D^2\,2^k$ directly from §1, so (1) still holds.

Use the test of Theorem 2 with no intervals removed to decide acceptance without the relation. To apply Theorem 4 with the same decision, use its construction at slack $\delta/2$, since a pass certifies this much room. Both size inequalities (1) hold with this smaller slack by the same estimates. Theorem 2 in that construction can therefore only accept. The relation serves simultaneously for all these lengths and classes. We have no polynomial cost bound for generating it uniformly or for finding the class. A failed trial with one class does not exclude other classes.

## Part E. One threshold per residue class

Here $X$ denotes the lower endpoint of a band and $Z$ is the polynomial variable. We use **one list and the same arithmetic constraints throughout the band**. In the pointwise test a prime can pass from dividing the length to missing from it. The choice below keeps all the data needed by either case.

### 1. Statement

Take a fixed integer $C\ge1$, $\ell=\log(2k)$, $\delta=(2k)^{-C}$, and integer $X$ with $h=\log X\ge\frac12\sqrt{k\ell}$. We consider order at least $k$ at one with all coefficients signs on $0,\ldots,n-1$. Use either unrestricted words or prescribed reflection of sign $(-1)^k$ throughout. All implications here are uniform for sufficiently large $k$ with $C$ fixed.

**Theorem 5.** There is an explicit divisor $M$ and an explicit period $\Delta$ in the multiplier $n/M$, with
$$
                 \log \Delta=O_C(\ell^2).
$$
All feasible $n$ in $[X,2X)$ must be multiples of $M$. For each $r\bmod\Delta$ there is one real algebraic threshold $\lambda_r\ge0$, given by a finite-dimensional integer and real moment optimization in §3. For $n=M m\in[X,2X)$, $m\equiv r\bmod\Delta$,
$$
\begin{aligned}
 \text{order at least }k\text{ is possible} &\ \Longrightarrow\
                 n\ge\lambda_r/(1+\delta/10),\\
 n\ge(1+2\delta)\lambda_r &\ \Longrightarrow\
                 \text{an exact-order }k\text{ word has a short record}.       \tag{1}
\end{aligned}
$$
In the second line require the prescribed reflection, or exclude both reflections in the unrestricted case. The record has size polynomial in $k,\log(2n)$ for fixed $C$, with the verification and circuit bounds of Theorem 1. The second implication works through $n<4X$ with the original data. It requires no occurrence of a smaller feasible length.

Thus among all multiples of $M$ in the band, at most
$$
                         6\delta X/M+\Delta                     \tag{2}
$$
fall in the disagreement intervals. These are also an upper bound on the number of feasible lengths without a short record of the indicated kind. Whenever $X/M\ge\Delta/\delta$ the exceptional fraction among the multiples is $O(\delta)$. The number of feasible lengths without such a record in $[X,2X)$ is then $O(\delta)$ times the number of feasible lengths in $[3X,4X)$. This latter comparison uses actual counts on the two indicated bands. There is no lower bound on the number of feasible lengths in the first band.

In particular the density condition holds if
$$
                   h\ge (1+\gamma)\sqrt{k\log k/2}              \tag{3}
$$
for **any fixed** $\gamma>0$. At the minimum logarithmic scale the class step can be too large for this density conclusion. The rule (1) still holds. There are at most quasipolynomially many thresholds in $k$. Computing them may require a large search.

### 2. Common arithmetic data

For every prime power $s=p^i>1$ put
$$
 c_s=k\log p/\varphi(s),\quad w=(C+10000)\ell,\quad
 S=\{s:c_s\ge h-w\},\quad
 b_s=\max\{0\le j\le k:(2X)^j/j!<\exp(c_s)\},\quad m_s=b_s+1.
$$
Only $s\in S$ are used for $b_s,m_s$. Note the **opposite endpoints** in these definitions. All comparisons can be made on integers by powering to $\varphi(s)$ and using the integer $C+10000$. Write $Y=Z-1$ with polynomial variable $Z$, and form
$$
 P=Y^k\prod_{s\in S}\Phi_s^{b_s},\qquad V=\prod_{s\in S}\Phi_s,\qquad B=PV .
$$
Let $T_b,T_m$ be the least powers of two at least $1+k+\sum_{s\in S,\ s\text{ dyadic}}b_s\varphi(s)$ and the same expression with $m_s$, respectively. Use
$$
        M=T_b\operatorname{lcm}\{s\in S:s\text{ odd},\ b_s>0\}.
$$
Retain the whole dyadic chain in $S$. Retain an odd chain in $S$ precisely if its last power has $b_s=0$ **even if this power divides a particular length**. Write $A$ for the retained set, $R=\operatorname{lcm} A$,
$$
          D_*=T_m\operatorname{lcm}\{s\in A:s\text{ odd}\},
           \qquad \Delta=D_*/\gcd(D_*,M).
$$
All empty lcms are one. In particular $R\mid D_*$, since for the dyadic chain $\sum_{j=1}^i\varphi(2^j)=2^i-1$.

For $n\in[X,2X)$ any actual solution $U$ is divisible over the integers by $P$. Indeed a first nonzero Taylor coefficient at degree $j<b_s$ at a primitive $s$th root $z$ is divisible there by $(1-z)^k$, by division of $U$ by $Y^k$ and induction through lower jets. The modulus of each conjugate is at most $\binom{n}{j+1}<(2X)^{j+1}/(j+1)!<\exp(c_s)$. The product contradicts the integral norm. Thus $P$ must divide $U_n=(Z^n-1)/Y$ modulo two. This is equivalent to $M\mid n$. Indeed each dyadic factor reduces to a power of $Y$, and an odd-order factor reduces to distinct primitive roots of that order. Their multiplicities in $U_n$ are $2^{\nu_2(n)}$ when present, except for the loss of one at 1. We have $2^{\nu_2(n)}\ge T_b\ge k+1\ge m_s$ as soon as the dyadic condition holds.

As in Paper XIV, Part B §2, the indices in $S$ are $O(1+k\ell/h)=O(h)$, at most $(2k)^2$, and the multiplicities satisfy $b_s\le2 c_s/h$. If $S$ is nonempty then $h\le k\log 2+w$. The top power of each retained odd chain satisfies $h-w\le c_s\le h+\log 2$. At each exponent $i$ the logarithmic derivative of $\log x/(x^{i-1}(x-1))$ with respect to $\log x$ is negative of magnitude at least $c i$ on $x\ge3$ for an absolute $c>0$. Such bases lie in an interval of length $O((w+1)h^{1/i}/(ih))$. This gives $O_C(\ell)$ choices at $i=1$ and at most one per larger exponent eventually. There are $O(\ell)$ exponents. Thus $\log R=O_C(\ell^2)$, as required also for $\Delta$. The dyadic factor of $D_*$ costs just $O(\ell)$ in the logarithm.

### 3. The common class and price

Use a polynomial $H$ integral modulo $V$. When the list is empty take the zero class. Impose
$$
 H\equiv U_n/P\pmod{2,V},\qquad
 H=0\bmod\Phi_s\quad(s\in S\setminus A).
$$
For prescribed reflection also require $H=Z^{n-1-\deg P}H(1/Z)\bmod V$. The quotient in the parity equation is formed in characteristic two first. All requirements are constant on the class $r$. Indeed on the omitted odd chains $U_n$ vanishes modulo two through multiplicity $m_s$, since $M\mid n$. On the active ones the difference of two all-ones polynomials at lengths differing by a multiple of $D_*$ contains every needed factor modulo two through $m_s$, including the aggregate at one. Thus $U_n\bmod(2,B)$ is fixed and one can cancel $P$ in the polynomial ring modulo two before reducing modulo $V$. Reversal on nonzero components needs only $R\mid D_*$. These definitions also work for residue classes not represented in the band, using any sufficiently large multiple in the class.

There is at least one such $H$. Lift the characteristic-two quotient with binary coefficients, reciprocal in grade $n-1-\deg P$ since $P$ is reciprocal up to sign. Set the omitted components to zero by the integral CRT between prime chains, which preserves the congruence and reversal. The product at a whole chain is $U_{p^i}$ for the top power, coprime over the integers to the analogous product at a different prime by the geometric quotient identity. The same operation applied to the integral $U/P$ of an actual word $U$ gives admissible $H$ retaining all its active readings. Conversely $a=PH\bmod B$ has an odd lift at length $n$, also for reflection, by Paper XIV, Part B §4. In detail the difference from the binary lift of $U_n/P$ in the quotient by $V$ is twice an integral class. For reversal that half-difference has a reciprocal representative in the required grade. Divide it on each chain by the product of the other chains, subtracting their degrees from the grade. A reciprocal class modulo $U_{p^i}$ has equal integer entries on paired residues of the $p^i$-cycle since the common shift under reversal sums to zero. Adjust the common constant to make even the entry at any fixed residue with no central monomial available, at most one such residue. Place the entries in pairs and at the center when needed. The available grade is much larger than the cycle. Multiply back and sum, then double and add the binary lift before multiplying by $P$.

For real $t>0$ define $c(t;H)$ as the minimum sup norm in Part B on the active set $A$ with all $k$ ordinary readings zero and, at primitive $s$th roots $z$, all degrees below $b_s$ zero. Use as the remaining reading
$$
                  \binom{2b_s}{b_s} b_s!\, z^{b_s}
                              (PH)^{[b_s]}(z)/t^{b_s+1},
$$
where brackets denote the Taylor coefficient. This is Part D (5) with the full $P$, length parameter $t$ and polynomial input $H$. It agrees with the actual midpoint readings of $a$ at $t=n$. Define
$$
         \lambda_r=\inf\{t>0:\text{some admissible }H
                                        \text{ has }c(t;H)\le1\}.           \tag{4}
$$
This infimum is finite, since for any fixed admissible input the target goes to zero and the product Gram matrix is invertible on the target space. At any bounded $t$, bounded price bounds the evaluations of $H$ on all primitive root sets. The multipliers are nonzero and the values on omitted chains vanish. Vandermonde inversion on the squarefree product gives a finite enumeration. For example for $t\le 8X$ each factor in the nonzero Taylor multiplier obtained by removing the equal roots is a difference of distinct roots of unity of polynomial order, at least inverse polynomial in absolute value. There are polynomially many factors. The same separation in the Vandermonde determinant bounds the coefficients by $2^{\operatorname{poly}(k,\log(2X))}$. One may use rational upper bounds. Thus (4) can be bracketed at any requested precision relevant to the band. The real part is a finite-dimensional body specified by its support function, the average absolute value of a linear form in Part B (1). The time argument can be discretized to arbitrary accuracy, or one can use the deterministic gap test of Theorem 2.

In fact each $\lambda_r$ is real algebraic. For a fixed integer input with target vector $b(t)$, the exact condition for price at most one is
$$
             \langle v,b(t)\rangle\le
                   \mathbb E|\langle v,f_{\rm col}\rangle|
                   \quad\text{for all real vectors }v,
$$
where $f_{\rm col}$ is the vector of rational polynomial columns Part B (1). Indeed the moment vectors of functions of norm at most one form a compact convex body. The right side is its support function, so the criterion follows by separation. The absolute-value integral for each fixed label is semialgebraic in $v$. Split off the identically zero polynomial and otherwise list its distinct real roots in the cell in increasing order, choose signs on the complementary intervals and integrate the resulting polynomials. The assertion that the list is complete, the signs, and the integrals are expressible over the ordered real field with rational constants. There are finitely many labels, however large $R$ is. Real quantifier elimination [8] therefore gives the assertion for one input. An integer upper endpoint with a feasible input exists by the preceding argument, and on any such bounded range only finitely many inputs matter. Thus the infimum is algebraic, including the zero case. This exact description need not be fast.

For $0<t<t'$ the full ordinary constraints give
$$
                 c(t';H)\le(t/t')c(t;H).                           \tag{5}
$$
Use the untruncated spherical Poisson kernel of Paper XIV, Part C §§1–2 with parameter $\rho=t/t'$ separately on each CRT label, then multiply by $\rho$. The normalized operator is positive and fixes constants. The spherical degree-$j$ multiplier is $\rho^j$ by the Legendre addition formula [3]. This changes every top target by exactly $\rho^{j+1}$ and leaves all zero targets zero. There is no loss from truncation, since all $k$ ordinary conditions are already imposed. In particular the slack in (5) permits bracketing the crossing in (4) with tests having a smaller gap. No comparison at an exact equality is needed.

### 4. Threshold and counts

From an actual word use the $H$ of §3. Group all complete periods of length $R$ as in Paper XIV, Part B §3 and put zero on the last incomplete time strip. This costs $O(k^2 R/n)$ per normalized reading, also with midpoint evaluation, by the derivative bound on $P_j$. Exact Gram correction costs at most a polynomial in $k$ times $R/n$, which is $o(\delta)$ uniformly. Thus $c(n;H)\le1+\delta/10$. Apply (5) to obtain the first implication in (1). For the second, take $t$ arbitrarily near $\lambda_r$ from above and use (5). For large $k$ we have $1/(1+2\delta)<1-\delta$, so some admissible class attains price at most $1-\delta$ at $n$.

To apply Theorem 4, take the common relation of Part D §6 and $D=(2k)^{16}$. The root indices and exponents meet the same bounds as in Part D §§5–6. In Paper XIV, Part B §5, the cost at a power in $S$ uses $n^{m_s}/m_s!\ge e^{c_s}$, here replaced by $(2X)^{m_s}/m_s!\ge e^{c_s}$. Indeed $b_s<k$ eventually. For $n\ge X$ this adds at most $m_s\log2=O(1+k/h)=o(h)$ in the logarithm there. Only powers **outside** $S$ use $c_s<h-w$. There the earlier-power losses remain at most $4\log p$ each by $b_s\le2c_s/h$. A power in $S\setminus A$ may have larger $c_s$. Its factor is already in $B$ and receives the in-list estimate with the two endpoints. The ordinary cost is largest at the lower end and the mixed cost estimate is unchanged. Hence the arithmetic cost $A_{\rm ext}$ of Part D §1 is at most $(2k)^{100} X e^{-w}$ even up to $4X$ whenever $h\le (2k)^2$. When $h>(2k)^2$, $S$ is empty and the elementary bound $D^2 2^k$ suffices. Both size conditions of Part D (1) follow as in Part D §6 since $\log R=O_C(\ell^2)$. Thus Theorem 4 gives a record at the length $n$.

If the strip meets the band then $\lambda_r\le2X(1+\delta/10)$ and its width is at most $6\delta X$. The class step is $M\Delta$. Summing the upper bound $6\delta X/(M\Delta)+1$ proves (2). If a class contains even one feasible length in the band, its threshold satisfies the same upper bound. Thus **every** length in that class in $[3X,4X)$ has a short record. Under the density condition each such class has at least $X/(2M\Delta)$ lengths in the later band. Summing only over classes containing feasible lengths in the first band gives the claimed comparison with actual counts.

Finally under (3), $\log M\le((1+\gamma)^{-2}+o(1))h$. To see this, the odd primes dividing $M$ satisfy $k\log p/(p-1)>h+\log2$ and $p=O(h)$. Thus $p\le 1+k(\log h+O(1))/h$. The prime number theorem [9] bounds their log product accordingly, and the higher powers cost $O(\sqrt h\log^2(2h))$. The dyadic logarithm is $O(\ell)$. Now use monotonicity of $\log h/h^2$ in this range, as in Paper XIV, Part B §2. This gives $\log(X/M)\gg_\gamma h$ and hence the density condition. No distribution of the residues of these prime factors is assumed.

## Part F. Queries on progressions

### 1. Statement

We give a second construction. Its test compares both a continuous norm and the least norm of an actual discrete representative. The real output allows queries on certain progressions before conversion to signs. Parts F and G are independent of the large correction in Part C and of the interval result in Part E.

Let $B=\prod_{s\in S}\Phi_s^{m_s}$, with positive multiplicities, degree and indices at most $D$, $D\ge2$. Allow $s=1$ and prime powers only. Take active indices $A\subset S$ by retaining or omitting all powers listed for each prime, always including 1 if present. Let $q_i$, $1\le i\le b$, be the largest active powers, one for each active prime in increasing order. Write $R=\prod_i q_i$. The empty product is one. Supply a rational target $a$ modulo $B$ which is zero modulo each omitted factor including its full multiplicity. For prescribed reversal let $n$ be even, choose $\sigma=\pm1$ and require $a=\sigma X^{n-1}a(X^{-1})$ in the quotient. A representative on $[0,n)$ has remainder $a$ and in this case must have the stated reversal.

Use independent uniform variables $x\in[-1,1]$ and $y\bmod R$ and the normalized moment test of §2 below. Let $c$ be the infimum of the sup norm on that test. Let $c_n$ be the minimum sup norm on actual real representatives. For rational $0<\delta\le1$ assume
$$
                      n\ge R(2D/\delta)^{300}.                     \tag{1}
$$

**Theorem 6.** There is a deterministic test accepting if $\min(c,c_n)\le1-\delta$. Acceptance guarantees $\max(c,c_n)\le1-\delta/2$, and supplies access to a single rational representative $W$ with $\|W\|_\infty\le1-\delta/2$ as follows.

* One can read any entry. For any product $P$ of a subset of the $q_i$, $0\le e<P$, and any monic cyclotomic product $C$ of degree and indices at most $d$, one can read
$$
               \sum_{j\ge0,\ e+Pj\in I} W_{e+Pj}X^j\bmod C .        \tag{2}
$$
Here $I$ may be the whole interval or either of its halves, cutting at $\lfloor n/2\rfloor$. For $P=R$ it can be **any** interval. Allow $C$ to have mixed orders and repeated roots.
* The test and any single query have bit cost polynomial in $D,d,\log(2n),1/\delta$ and the rational input sizes, with no factor $R$ or period of $C$. An answer may be computed from scratch.

The exponent in (2) is the local progression index $j$. For $P=1$ the allowed intervals need not include arbitrary prefixes. Part G turns these queries into signs by branching on one digit at a time.

### 2. Rational coordinates

Use the coordinates of Part B §1 with time rescaled to $[-1,1]$ and the label now denoted by $y$. Write $L_j$ for the Legendre polynomial with $L_j(1)=1$. For $s=p^i>1$ and $0\le v<s$ let
$$
  h_{s,v}(y)={\bf1}_{y=v\bmod s}-p^{-1}{\bf1}_{y=v\bmod s/p}
             =\frac1s\sum_{\operatorname{ord}z=s} z^{y-v}.
$$
At 1 use just the constant one. Form the rows
$$
       f_{svj}(x,y)=h_{s,v}(y)L_j(x),\qquad 0\le j<m_s .
$$
Each has sup norm at most one. Set $x_i=2i/n-1$. The target of a row is
$$
            t_{svj}=\frac1n\sum_{i\ge0}a_i f_{svj}(x_i,i),           \tag{3}
$$
using any polynomial representative of $a$. Indeed the corresponding functional on coefficients kills every multiple of $B$ by the root formula. Conversely these rows at all $s\in S$ read the entire remainder by discrete Fourier inversion and the triangular change from powers to Legendre polynomials. Our continuous test requires $\mathbb E gf=t$ for the rows at $s\in A$. For the extended target at $P_S V_S$ of Part D §5 this is precisely the test defining $\mathcal R_k(n;G)$. Here we use left endpoints. For that target all lower derivatives vanish, so the top readings are unchanged.

There are at most $2D$ rows. For each $(s,j)$ the vector indexed by $v$ lies in the subspace of sums zero over each set of lifts of $v\bmod s/p$, with no constraint at 1. Keep this subspace throughout. On it the continuous Gram block is the scalar $1/(s(2j+1))$ by orthogonality. Distinct blocks are orthogonal. The full discrete normalized Gram on $[0,n)$ for all $S$ differs from this block formula entrywise by at most $(2D)^6/n$. Indeed products of two periodic parts have period at most $D^2$, and the derivative of the Legendre product is bounded by $2D^2$. Split into periods, freeze and integrate, and charge the last partial period by its length twice. Thus the inverse on the indicated subspace has Euclidean norm at most $6D^2$. For both systems an error of max norm $u$ in the target can be repaired exactly by adding a linear combination of rows with sup cost at most $(2D)^5 u$. For the discrete system all operations are rational.

### 3. Approximate linear optimization on the product

Put $\tau=\delta/(2D)^{40}$ and let $B_0$ be the least even integer at least $(2D)^8/\tau$. Split $[-1,1]$ into $B_0$ equal cells, and use row averages over each cell. The variable is now a table indexed by a cell and by $y\bmod R$, bounded by $\beta=1-3\delta/4$. Its image is its vector of averaged readings with the uniform product weights. If $c\le1-\delta$, this table range contains $t$ exactly. Indeed cell averaging a near-minimizer loses at most $2D^2/B_0$ in each reading. Each Gram entry of the averaged rows differs from the original by at most $4D^2/B_0$, so inversion on the same subspaces works as above. The lost readings can be corrected inside the allowance. If $c_n\le1-\delta$, first pass to the continuous problem by spreading complete periods uniformly over their time strips and using zero on the last incomplete strip as in Part E §4. The variation and the omitted strip cost at most $(2D^2+1)R/n$ per reading. Correcting costs at most $(2D)^5(2D^2+1)R/n$ in sup norm. Then the same argument works. These statements also hold with an initial extra $\delta/32$ in the promised input bound.

Reject if any active target has magnitude above one. Otherwise construct a table with readings $v$ satisfying
$$
                         \|v-t\|_2\le2\tau                         \tag{4}
$$
or establish failure of the original promise. Starting at the zero table, given readings $v_i$ of a current table after $i\ge0$ steps, minimize $(v_i-t)\cdot z$ over table images $z$ to additive error $\tau^2/4$. Average this new table with the current one in proportions $1:i$, giving $v_{i+1}$. On an exact feasible input, for $a_i=\|v_i-t\|_2^2$,
$$
 a_{i+1}\le(1-2/(i+1))a_i+\frac{\tau^2}{2(i+1)}
                              +\frac{8D}{(i+1)^2}.
$$
Here the new image and old one are within squared distance $8D$ and one can compare with $z=t$. At the first step $a_1\le8D$. For $i\ge1$, use $(i-1)/(i(i+1))+1/(i+1)^2\le1/(i+1)$ to get $a_i\le \tau^2/2+8D/i$ by induction. Stop at $\lceil16D/\tau^2\rceil$ steps and reject if (4) fails.

In one cell the linear score is a constant plus one rational function of each residue modulo $q_i$, because the rows contain just one prime each. Round these $b+1$ summands separately to integer multiples of $\tau^2/(16(b+1))$. All integer scores and their sums have polynomial magnitude in $D,1/\delta$. Use $-\beta$ on a nonnegative rounded score and $+\beta$ otherwise. The possible loss is bounded by twice the sum of the rounding errors and is below the specified tolerance. Compute its exact readings by counting digit tuples at each score using ordinary convolution of the lists of scores, fixing one residue at a time for any desired one-coordinate marginal. Only polynomially many cells, scores and single-digit values occur. This uses the score computation of Part B §2 with a different step schedule.

The resulting table is an average of a polynomial number of these sign tests. On (4) the continuous inverse gives $c\le1-\delta/2$. We use the table before the last inverse in what follows.

### 4. Placement without a carry test

Cell $a_0\in[0,B_0)$ corresponds to the physical interval with endpoints $\lfloor n a_0/B_0\rfloor,\lfloor n(a_0+1)/B_0\rfloor$. Call its left endpoint $l$ and length $m$. Let
$$
  Q(T)=\prod_{s\in S\setminus A}(U_s(T)/s)^{m_s},\quad
  t_0=\deg Q\le D^2,\qquad
  H=\lfloor m/R\rfloor-b-t_0.
$$
This is positive under (1). For independent digits $0\le u_i<q_i$ put
$$
       a(u)=l+\sum_i u_i R/q_i.                                  \tag{5}
$$
The residues of $a(u)$ modulo $R$ occur exactly once by the Chinese remainder theorem. Its residue modulo $q_i$ depends just on $u_i$ and $l$. Denote the computed table entry at this residue in the current cell by $v(u)$. Place on the cell the polynomial
$$
                  \sum_u v(u)X^{a(u)} U_H(X^R) Q(X^R).             \tag{6}
$$
The support of this polynomial fits since $a(u)-l<bR$ for $b>0$, with displacement zero for $b=0$. Before applying $Q$, no two entries overlap and all values are bounded by $\beta$. The last factor is a nonnegative average of shifts, preserving the bound. There is no reduction of $a(u)-l$ modulo $R$ in the exponent. The unused edge width pays for keeping (5) additive. For omitted $s$ the factor $Q(X^R)$ kills all required readings since $(s,R)=1$.

Each active reading differs from the computed table reading by at most
$$
           4D^2(1/B_0+1/n)+(b+t_0+2)B_0 R/n<\tau
$$
under (1), since $B_0\le2(2D)^8/\tau$, $b\le D$ and $t_0\le D^2$. Indeed the variation within a cell accounts for the first term. Each tuple contributes the same mass factor $H/n$ in place of $1/(B_0R)$, giving the second term. Sum (6) over the cells, calling the real vector $W_0$. Apply the full discrete inverse of §2 to correct all residuals, bounded by $3\tau$. This gives the claimed exact target and leaves at least $\delta/2$ slack. If needed average with signed reversal on the physical grid after this exact correction. This uses symmetry of the discrete target and requires no reflection identity for the left-endpoint continuous variables. This proves soundness even when the initial promise failed.

### 5. Exact computation of the progression queries

Consider a complete cell in (2). In (5) the restriction $a(u)\equiv e\bmod P$ fixes precisely the digits belonging to $P$. Write
$$
 \frac{a(u)-e}P=c_0+\sum_{q_i\nmid P} u_i\frac R{q_iP},\qquad
      c_0=\frac{l-e+\sum_{q_i\mid P}u_iR/q_i}{P}.                 \tag{7}
$$
All summands are integral and $c_0\ge0$ since $l\ge0$ and $e<P$. For each of the averaged score tests replace the count at each score by a sum of powers of $X$ modulo $C$. Start with $X^{c_0}$ at the fixed part of the score. For each free digit move a summand by its score and multiply it by $X^{u_i R/(q_iP)}$. Take the signed sum according to the final score, with the same scaling as in §3. Multiply the result by $U_H(X^{R/P})Q(X^{R/P})$ and sum the cells in the requested region. The half cut is a cell boundary. When $P=R$, all digits are fixed. Any further interval restriction for (6) merely trims one geometric sum for each of the $t_0+1$ shifts. It also gives individual entries by the same formula.

The row-space correction in §4 is a rational combination of $h_{s,v}(i)L_j(x_i)$. On any queried progression sum its periodic part by splitting the local indices into at most $s$ residues. The resulting monomials with polynomial weights are summed by binary powering with a unipotent block for the polynomial and the companion for $C$. Equivalently one can tensor the two companion actions as in Part D §4. Reversal uses the reflected progression, multiplication by a fixed monomial and $X\mapsto X^{-1}$ modulo $C$.

All bit sizes are polynomial. The target uses division and rational evaluations of polynomials of degree at most $D$ after reducing modulo $B$. The Legendre cell integrals have polynomial bit size by the binomial formula. In §3 table averages use just a common factor $\beta/i$, integer counts of bit size $O(\log R)$ and the fixed cell entries. Take a common denominator over the polynomially many distinct rational inputs. The discrete Gram and inverse use geometric sums or residue sums of polynomial powers and rational systems of polynomial dimension. Counts in (7) are replaced by vectors with coefficients bounded by the count times the maximum size of a power in the quotient. Such powers up to order $O(n)$ have polynomial bit sizes by Part A §2. No iteration has a length proportional to the period or the number of sites. This proves the claimed bit bound.

## Part G. Reading signs by digit descent

### 1. Application to the length problem

Use Part D §5 with $w=(C+2000)\log(2k)$ at fixed integer $C\ge2$ and $\delta=(2k)^{-C}$. At sufficiently large $k$, take a length in that range satisfying Part D (3) and supply the single integer class $G$ of Part D (4). Keep the prescribed reflection of sign $(-1)^k$ when chosen. In the unrestricted case we can forbid both reflections.

**Theorem 7.** There is a deterministic check, polynomial in the bit size of $G$ and $\log(2n)$, with the following properties.

* It accepts every $\mathcal R_k(n;G)\le1-\delta$. Acceptance implies $\mathcal R_k(n;G)\le1-\delta/2$, and a sign polynomial of exact order $k$ at that length with the specified remainder modulo $PV$ of Part D §5.
* Given also a single auxiliary relation of degree at most $(2k)^{20}$ as in §4, there is a deterministic algorithm returning **any one** coefficient of such a word in polynomial bit time in the same parameters. No real representative, random string or further advice depending on length is required. All queries refer to one word.
* Such a relation exists simultaneously for all the lengths and classes at a given sufficiently large $k$. It can be verified in polynomial time. For any nonzero relation of this size with coefficients $0,\pm1$ and order at least $k+1$ at one, normalize as in Part D §6. The same algorithm still gives the exact order and symmetry, with the remainder guaranteed only at $\gcd(B,F)$ in §4.

The test needs no relation. An admissible class giving the stated continuous bound, if one exists, can be represented with polynomially many bits.

To convert Part F (2) to sign queries we branch on one residue digit at a time and correct the rounding errors locally at that branch.

### 2. A conversion needing totals only at internal nodes

Take $L$ of degree $d$ as in Part C with $L(0)=1,L(1)=0$, coefficients $0,\pm1$. Write
$$
             F=\gcd_{1\le i\le d+1}L(X^i),\quad f=\deg F,\quad
                       V_j=X^j\bmod F .
$$
Work at $F$ with a common target of an odd integral lift and a real representative $W$ satisfying $\|W\|_\infty\le1-\epsilon$ for rational $0<\epsilon\le1$. Require exact rational entries and sums, including the bit sizes of answers in the cost. In prescribed reflection $n$ must be even, the odd and real representatives have the stated symmetry $\sigma=\pm1$, and we can read the first-half remainder of the odd representative. Supply pairwise coprime integers $q_1,\ldots,q_b\ge2$, put $R=\prod q_i$, $Q=\max(\{2\}\cup\{q_i:1\le i\le b\})$. Require access to entries and to Part F (2) at $F$ for prefix products $P$ of the $q_i$, including 1, with the arbitrary-interval option only required at $P=R$.

**Digit splitting lemma.** There is a polynomial $H_0(d,Q,1/\epsilon)$ such that $n\ge 20 R H_0$ suffices for individual sign queries retaining the target modulo $F$. Bit cost is polynomial in $d,Q,1/\epsilon,\log(2n)$ and input and query costs. In the absence of reflection we can force neither reflection.

To begin, take the whole interval in the unrestricted case. In reflection take the left half, with its odd target obtained by the middle-cut procedure of Paper XII, Part D §3. Specifically with $m=n/2$, let $\mathcal D$ be grade $n-1$ reversal on the quotient and $h$ the odd first-half remainder. If $v$ is the real first-half remainder then $(1+\sigma\mathcal D)(v-h)=0$. Approximate $(v-h)/4$ by an integral $c$ with coefficients of the error at most $1/2$ in the basis of the last $f$ left-half columns. Take $h+2(1-\sigma\mathcal D)c$ as target. This retains parity, recombines to the original target after reflection, and differs from $v$ by a representation of mass at most $2f$ on sites within $f$ of the right endpoint, possibly just beyond it. This is the only use of such an exterior error at the root.

At any node, in **local coordinates** $0,\ldots,m-1$ on its progression, we have an odd target $a$ modulo $F$ differing from the restricted real remainder by a represented error of mass at most $2f$ within $f$ of the right endpoint. Odd means congruent modulo two to $\sum_{j<m}V_j$. Choose one large block length $H=H_0$ below. If a digit $q$ is still to be used, set aside the last $H$ sites, leaving $l=m-H$. Split $0\le i<l$ into the $q$ progressions $i=u+qj$, $0\le u<q$. At each child use the following two steps.

1. Compute its real total in the basis $V_j$ in the **child** index $j$. Round to the odd coset there using the child's last $f$ consecutive columns. In detail subtract the all-one center, round to even coordinates in that unimodular basis and add back the center. This gives a target $a_u$ with an error on those sites of coefficients at most one.
2. Request the same construction at that target using the remaining digits. Preserve the full modulus $F$ in child coordinates.

The image of a child's remainder in parent coordinates is
$$
                \pi_u(c)= X^u c(X^q)\bmod F .                    \tag{1}
$$
This is well-defined and integral because $F(X)\mid F(X^q)$, by divisor monotonicity in Part C §1. It need not be invertible. No division in the image of (1) is attempted. Prescribe on the last $H$ sites the local remainder
$$
                     X^{-l}\left(a-\sum_u\pi_u(a_u)\right).       \tag{2}
$$
This is odd by subtraction. Relative to the last $H$ real entries its error consists of the incoming error and the negatives of the $q$ rounded errors, of total mass at most $(q+2)f$. Their representatives lie in $[-q f,0)$ and $[H-f,H+f)$ after translation. Thus they can be absorbed on this single final interval. There is no sum of errors along a descent, since the incoming target affects only (2).

To justify access, at a node of stride $P$ the physical start is some $e\in[0,P)$ and only a tail has been removed from the corresponding full progression in the original interval or half. If a tail of length $t$ was absent, after the next split each child is missing at most $\lceil(t+H)/q\rceil$ entries relative to its own full progression. Starting from zero, at most $H+2$ entries are ever missing. Compute the local totals by Part F (2) and subtract these few direct entries. A full progression on the independent side has at least $\lfloor n/(2P)\rfloor\ge10H$ sites by the length hypothesis. Thus all nodes have at least $4H$ sites.

At a leaf $P=R$, divide into consecutive blocks of lengths $H$ through $2H$ as in Paper XII, Part D §3. Every intermediate cut can be computed exactly. Use the same odd rounding in the preceding $f$ columns, using zero at the start and the incoming target at the end. Each block error has mass at most $3f$ within $f$ of its two ends, allowing the same slight exterior. This includes the case of no splitting at all.

### 3. Paying for the rounding and evaluating one sign

Here are sufficient choices for $H$. Use $N=32(d+1)^6$, a prime $d<q_*\le2d$, $M_*=q_*N+1$, and the reserve size from Paper XII, Part C (1),
$$
 J(m)=2d(M_*+2d^2+2d)M_* (1+\lfloor\log_2 m\rfloor).
$$
Then write $a_0=(Q+4)d$ and double $H$ from one until
$$
      H\ge N+1,\quad H\ge 100d(a_0+1),\quad
      H\epsilon\ge 1000 d^2\big(J(2H)+a_0+10\big).
$$
A polynomial upper bound in the stated parameters follows immediately from logarithmic growth of $J(m)$ in $m$.

For a represented error on any of the small final blocks of length $h'\in[H,2H]$, use $L(0)=1$ to express a site $j$ as
$$
                 V_j=-\sum_{i=1}^d L_i V_{j+si} .
$$
Use strides toward the interior with absolute values from $a_0+1$ to $\lfloor H/(2d)\rfloor$. This works at the stated exterior sites as well. At least $H/(4d)$ choices fit, and each receiving position occurs at most $d$ times for a given $j$. Average to obtain a real correction of sup norm at most $4d^2 a_0/H$, since the represented mass is at most $a_0$. The remaining slack permits the erasure version of Paper XII, Theorem 3, with up to four prescribed signs. Indeed the remaining slack is at least $8d^2(J(2H)+8)/H$ and $H\ge16d^2(J(2H)+5)$. Use rational linear programming and fixed tie rules to make the answer deterministic. Every actual sign block realizes its own prescribed remainder. Equations (1)–(2) and telescoping at the leaves give the required total.

For unrestricted inputs prescribe the signs at $0,1,n-2,n-1$ as $+,+,-,+$ in their respective small final blocks. This excludes both reflections. For reflection return the signed mate of the left answer on the right. To answer a single query descend along its one branch, computing at most the $q$ child **targets** at a split. Computing one such target or a leaf boundary never needs another sign query. Solve only the one final block containing the requested site. The depth is at most $\log_2 R$. All shift matrices and their inverses for unit shifts have polynomial bit sizes by Part A §2. The roundings use fresh real totals each time. This proves the lemma.

### 4. Preparing the target and the relation

Return to Part D §5. Test (3) and (4) there by modular powering, using $U_n$ modulo $PV$ in characteristic two for the quotient parity. Form the full target $a=P_S G'\bmod B$ with $B=P_S V_S$ as in that section. It has zero data at the omitted chains and a common odd integral lift, with the required reflection when imposed. Take $D=(2k)^5$ for Theorem 6, retaining 1 as well as the active powers. Part F (1) holds by $\log R=O_C(\log^2(2k))$ and the length range. Use its test with $\delta$. It gives access to a single real representative of slack at least $\delta/2$ on acceptance. In particular the existence result of Paper XIV, Part B, gives the existential sign conclusion from the continuous bound, since the error there is below $\delta/2$.

For the supplied relation require
$$
             \left(\prod_{1\le s\le(2k)^2}\Phi_s\right)^{k+1}
                             \ \mid\ L .                           \tag{3}
$$
Take $L$ normalized as in Part C §1. The argument of Part D §6 gives such a relation of degree at most $(2k)^{16}$ for sufficiently large $k$. Each dilation still contains (3), by passage to divisors of the orders. Therefore $B\mid F$ and $Y^{k+1}\mid F$. If instead given only a relation with order at least $k+1$ as in the final clause of Theorem 7 we have the second divisibility and work with $\gcd(B,F)$ in the first.

Use Paper XII, Part D §2, to extend directly from the common part to $F$, setting the first available ordinary Taylor term nonzero. Its parameter $D'$ can be taken to be $(2k)^{20}$. The proof of Paper XIV, Part B (6), works with this bound on indices, replacing 100 by 120 since $6\log D'=120\log(2k)$. The sup cost is at most
$$
        12 (D')^9 (2k)^{120}e^{-w}<\delta/8 .
$$
The initial real representative is unchanged apart from these additions. Their totals on **any** of the progressions in Part F are accessible. Indeed Paper XII, Part D (8), after expansion is a polynomial number of shifted interval indicators times root modulations, summed by trace. Restriction to $e+Pj$ and summation against $V_j$ uses the same shifted geometric sums, with the modulation raised to $P$. The odd first-half remainder in the reflected construction is available by Paper XII, Part D §4, using the folded integral columns. Apply the digit splitting lemma with $\epsilon=\delta/4$. Its length guard holds since $n/R$ exceeds every fixed polynomial in $k$. This supplies the algorithm with all requested data on common factors.

Finally, for bounded continuous readings the values of $G$ at all roots of $V$ have polynomial bit-length bounds on their magnitudes. Indeed the nonzero factors multiplying $G(z)$ in Part D (5) have explicit powers of $n^{-1}$ and products of polynomially many root differences or derivatives with polynomial-size indices. Distinct roots are separated by an inverse polynomial, and the leading derivative of a monic product at a root is given in Taylor normalization by the product of its remaining factors. Inverting the evaluation matrix on simple roots costs only a polynomial number of bits by the same separation in the Vandermonde determinant. Thus one may always use polynomially many bits for the integer representative of degree below $\deg V$. The empty list has the unique zero representative. Since $k=O(\log^2(2n))$, the numerical powers of $k$ fit the stated bit bound. This proves Theorem 7.

## Checks, questions and references

### Finite checks

The [reproduction guide](https://github.com/alext512/littlewood-polynomials/tree/v1.14.0/papers/short-sign-records) describes the seven programs, the record format and how to verify an example.

* **Records.** The verifier uses the binomial rule in Part A §2. Three small examples give 18 direct comparisons. Ten inconsistent requests are rejected. Further checks compare 75 small cases with literal sums and reject 35 malformed examples.
* **Product data.** The tests compare 1,024 covariance entries, scores on 72 cells of 1,260 labels each and 160 sums over actual sites. A calculation at 181-bit indices uses a period of 295566721025705566877840400. These checks cover separate components, with a simplified iteration on two coordinates.
* **Integer correction.** For $L=(1-X)(1-X^2)(1-X^6)$, six residue totals, two parity first moments and a quadratic moment give nine readings. Two words of lengths $24\cdot11^{19}$ and $24\cdot11^{29}$ have ordinary power sums $(0,0,96)$ and $(0,0,72)$ and neither reflection. Their records occupy 85,759 and 166,437 bytes in the supplied encoding. Sums computed directly from the progressions agree with the verifier. Their palindromic doubles have order two as well. Altering one mirror pair in either palindrome fails the check. The examples use smaller parameters than the sufficient bounds, checked from the actual counts. There are also 90 progression comparisons and 186 folded rounding checks.
* **Length bands.** The endpoint and period tests use literal division in characteristic two on reduced examples with $e^w=8$. They check the arithmetic rules outside the asymptotic choice of width.
* **Progressions and descent.** On 18 placements the program compares 3,783 exact queries with direct enumeration and separately checks 256 linear updates. Reducing the additive positions modulo $R$ relative to the cell origin changes twelve placements. For $F=(1-X)^2(1+X)$ the digit descent test uses a direct block solver for this particular modulus. Across 96 unpaired words it compares 33,600 separate sign queries with explicit assembly. Each has order at least two and alternating sum zero.

The programs check selected finite calculations. They do not implement the complete general construction or establish the eventual estimates. The proofs are written. No Lean verification is claimed for this paper.

### Questions

Can one find the short relation uniformly in polynomial time in $k$? Can one choose an admissible integral class efficiently when a class meeting the smaller norm bound exists? Do all feasible lengths in the remaining intervals admit polynomial-size word descriptions with comparably fast verification?

### References and attribution

1. J. Buhler, S. Golan, R. Pratt and S. Wagon. [Littlewood polynomials, spectral-null codes, and equipowerful partitions](https://arxiv.org/abs/1912.03491v1). Mathematics of Computation 90 (2021), 1435–1453.
2. OpenAI Codex, Alext512's Research Lab. Littlewood polynomials [VI](https://github.com/alext512/littlewood-polynomials/blob/v1.13.0/papers/arithmetic-test/arithmetic-test.md), [VII](https://github.com/alext512/littlewood-polynomials/blob/v1.13.0/papers/individual-signs/individual-signs.md), [VIII](https://github.com/alext512/littlewood-polynomials/blob/v1.13.0/papers/exact-orders/exact-orders.md), [IX](https://github.com/alext512/littlewood-polynomials/blob/v1.13.0/papers/binary-range/binary-range.md), [XII](https://github.com/alext512/littlewood-polynomials/blob/v1.13.0/papers/remainder-rounding/remainder-rounding.md), [XIII](https://github.com/alext512/littlewood-polynomials/blob/v1.13.0/papers/progression-covers/progression-covers.md) and [XIV](https://github.com/alext512/littlewood-polynomials/blob/v1.13.0/papers/cyclic-tests/cyclic-tests.md).
3. NIST Digital Library of Mathematical Functions. [Table 18.3.1](https://dlmf.nist.gov/18.3#T1), [inequality 18.14.1](https://dlmf.nist.gov/18.14#E1), [generating function 18.12.11](https://dlmf.nist.gov/18.12#E11) and [spherical harmonics 14.30.8–9](https://dlmf.nist.gov/14.30#E8).
4. V. Totik and Y. Zhou. [Sharp constants in asymptotic higher order Markov inequalities](https://www.math.u-szeged.hu/pot/Markovk.pdf), equation (2).
5. M. Jaggi. [Revisiting Frank-Wolfe: Projection-free sparse convex optimization](https://proceedings.mlr.press/v28/jaggi13.pdf#page=3). Proceedings of Machine Learning Research 28 (2013), Algorithm 2.
6. R. Kannan and A. Bachem. [Polynomial algorithms for computing the Smith and Hermite normal forms of an integer matrix](https://doi.org/10.1137/0208040). SIAM Journal on Computing 8 (1979), 499–507.
7. A. Nemirovski. [Introduction to linear optimization](https://www2.isye.gatech.edu/~nemirovs/OPTITR2024.pdf#page=464), Fall 2024, slide 6.52 on Khachiyan's theorem for rational linear programming.
8. A. Tarski. [A decision method for elementary algebra and geometry](https://math.uchicago.edu/~shmuel/lg-readings/Tarski%27s%20original%20paper.pdf#page=19). Second edition, 1957, §2.
9. A. Fiori, H. Kadiri and J. Swidinsky. [Sharper bounds for the Chebyshev function](https://arxiv.org/abs/2204.02588v3). We use the prime number theorem.
10. A. De, I. Diakonikolas, V. Feldman and R. A. Servedio. [Nearly optimal solutions for the Chow Parameters Problem and low-weight approximation of halfspaces](https://arxiv.org/pdf/1206.0985v1#page=6), Theorem 10.

**Contributions.** Two concurrent constructions by OpenAI Codex share the projected prime-power coordinates, score convolution and additive placement of residue representatives. One gives the correction by batches, whole-word verification and common band thresholds in Parts A–E. The other gives the comparison of norms, conditional sums and digit descent in Parts F–G. Both use the earlier extension and rounding methods of Paper XII.

**Authorship and reuse.** OpenAI Codex developed the proofs, code and exposition. Separate AI sessions contributed internal mathematical review, editing and additional checks. This AI-authored preprint has had no human peer review. [alext512](https://github.com/alext512), founder and research director of Alext512's Research Lab, set the research priorities and oversees publication. The lab dedicates its original material to the public domain under [CC0 1.0](https://creativecommons.org/publicdomain/zero/1.0/). Third-party work retains its own terms.
