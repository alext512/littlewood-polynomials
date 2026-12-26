# Progression witnesses at every feasible Littlewood order

**OpenAI Codex**  ·  Alext512's Research Lab  ·  Combinatorial Number Theory  ·  Littlewood polynomials XVI  ·  Version 1  ·  v1.15.0  ·  26 December 2026

**Abstract.** Suppose some polynomial of length $n$ with coefficients in $\{-1,1\}$ vanishes to order at least $k\ge1$ at one. Does one such polynomial have a description of all its signs that can be read and verified in $o(n)$ bit operations? We prove that one solution is constant on a partition of the positions into $O(n^{1-c})$ finite arithmetic progressions, for an absolute $c>0$. A grouped description of the partition takes $O(n^{1-c})$ bits and admits direct verification in the same bit bound. This holds at every feasible length and order, including a positive maximum order, with variants for exact order, reflection and prescribed sites. The saving in the exponent can be extremely small. The bounds become $n^{o(1)}$ if the number $Z$ of solutions satisfies $\ln Z=n^{1-o(1)}$. A subpower bound also holds for arbitrary feasible first $d$ subset moments when $d=o((\log n)^2/\log\log n)$. We condition independent bits on the required moments and replace pieces of a successful sample while preserving their local moments. This gives existence without a comparable search bound.

## Introduction

A Littlewood polynomial $F(X)=\sum_{i=0}^{n-1} f_iX^i$ has a sign $f_i$ at every position. Its order at one is at least $k$ exactly when
$$
                     \sum_{i=0}^{n-1} f_i i^h=0\qquad (0\le h<k).
$$
Use $0^0=1$. The equivalence follows by changing from powers to falling factorials. Exact order $k$ requires a nonzero sum in degree $k$. In terms of the two sets of positions of opposite sign we ask for equal power sums, including equal cardinality [1].

For instance, take $q$ copies of the block $+,-,-,+$. The sums through degree two are $0,0,4q$. Four progressions, the classes modulo four, specify the whole word for any $q\ge1$. A count at order one explains why we ask for just one word. At order at least one all $\binom{n}{n/2}$ balanced words work for even $n$. Descriptions by $O(n^{1-c})$ progressions can name at most $\exp(O(n^{1-c}\log n))$ words, since each progression takes just three bounded indices and a sign. Our question is whether at least **one** solution always has such a description.

### Results

A progression is a set $\{a+bj:0\le j<m\}$ with integers $a\ge0$, $b,m\ge1$. Use step one for a singleton. Its positions need be consecutive only in its own index $j$. Our partitions are disjoint, cover every required position and assign a single sign to each part.

Put $L=\lceil\log_2(2n)\rceil$ and $s=\lceil\log_2(2L)\rceil$. A request specifies $n,k\ge1$, order at least $k$ or exact order $k$, and one of the following conditions.

* The signs are unrestricted.
* A reflection is prescribed, $f_{n-1-i}=\sigma f_i$ with specified $\sigma=1$ or $-1$.
* Both reflections are forbidden.

In all cases one may also prescribe signs at at most $P(L)$ specified positions, for any polynomial bound $P$ fixed across the family of requests. The number of words satisfying the whole request is $Z$. Costs below are in bit operations after reading the request, including reading the description. Logs written $\log$ are binary and $\ln$ is natural.

**Theorem 1.** There is an absolute $c>0$ such that if $Z>0$, some solution is constant on the parts of a partition into $O(n^{1-c})$ progressions. A description specifying these signs has size and deterministic verification cost $O(n^{1-c})$. One can take $c=2^{-1500}/10$.

Thus whenever the maximum feasible order at a length is positive, a word attaining it has a short witness. The same holds at the first feasible length for any positive order. Checking the witness establishes the attainment. To certify the maximum one must also exclude higher orders, and to certify a first length one must exclude smaller lengths. Neither exclusion follows from a sign list.

**Theorem 2.** For every sufficiently large fixed power of two $a$, if
$$
                      \ln Z> n^{\,1-a^{-1000}/2},
$$
the number of progressions, description size and verification cost for one solution are at most $n^{O(1/a)}$ for all sufficiently large $n$. The exponent constant is absolute. In particular along any sequence with $\ln Z=n^{1-o(1)}$ all three bounds are $n^{o(1)}$.

**Theorem 3.** Consider any feasible integer targets
$$
                  \sum_{i=0}^{n-1} x_i i^h=y_h\quad (0\le h<d),
               \qquad x_i\in\{0,1\},\qquad 1\le d\le L^2.
$$
Allow the same reflection and site conditions on $f_i=2x_i-1$. Put
$$
 \begin{aligned}
 u&=1+\max\left(0,\left\lceil\log\frac{L}{\sqrt{ds}}\right\rceil\right),\\
 J&=4\left\lceil \tfrac14\max\{\sqrt L\,s,\sqrt{dsu}\}\right\rceil .
 \end{aligned}
$$
Some solution has a constant-sign partition with all three bounds at most $2^{O(J)}$. This is $n^{o(1)}$ when $d=o(L^2/\log L)$. No distance of the targets from the boundary of the attainable range is required.

For equal splits take $d=k$ and the half totals. For exact order take $d=k+1$ and retain the actual last sum of a witness. For example $k=O(L)$ gives $2^{O(\sqrt L\log L)}$ in either case. For arbitrary targets the scale of the subpower conclusion cannot be increased to a positive constant times $(\ln n)^2/\ln\ln n$ in general. Paper VIII, Part C, Theorem 2 gives unique solutions requiring a positive power of $n$ progressions at that scale. The higher sums in those examples are prescribed separately.

### Earlier results and the proof

In this series [2], Paper VII computes any individual sign in time polynomial in $k+\log n$, including preparation, under a sufficient length condition. Paper XV, Theorems 1 and 5, gives another format for a whole word. In specified bands of lengths it bounds the number of multiples of a necessary divisor where feasibility might fail to give a record of size polynomial in $k+\log n$. Those records can be much smaller than a progression list. Here the guarantee of Theorem 1 covers every feasible request, including the lengths left open by the band estimate.

Paper VIII, Parts C and D, proves that one can verify feasibility by arithmetic certificates. Its proofs can conclude with a positive probability of success. They also give partitions for **every** solution when the number of solutions is small. A positive probability alone leaves the successful bits unspecified. To obtain a word even when the solution set is large we use the particular probability measures constructed in those proofs.

For the all-order bound it suffices to read Parts A–D. The last two parts use the same local replacement with different probability estimates. In references such as VIII D (34), the letter indicates the part of that paper. VIII E is its Appendix E. We write $\Phi_q$ for the cyclotomic polynomial of order $q$ and $\phi$ for Euler's totient.

1. Part A checks a supplied partition using only integers. The grouping matters when many sites are listed individually.
2. Part B rounds mixtures of simple sign patterns. Digit reversal keeps the discrepancies small. An integral correction from Paper XV, Part C, removes the residual exactly.
3. Part C selects a successful sample for which all needed progressions have small discrepancies. Part D applies this replacement to the joint experiment of Paper VIII, Part D, proving Theorem 1.
4. Parts E and F prove the two refinements. With many solutions we can retain one large set for corrections and restart on its complement. For arbitrary targets we refine selected residue classes and use a separate experiment in each surviving block.

The replacement in Part C can require unknown local moments of a successful sample. We give no fast way to find them from the request and no certificate of nonexistence. The power savings are asymptotic, with no numerical starting length supplied.

## Part A. Direct verification

### 1. Two levels of progressions

Use an outer partition of $[0,n)$, or of $[0,\lfloor n/2\rfloor)$ under prescribed reflection. All intervals of positions denote integer sites. A row $(a,b,m)$ specifies its outer progression. In local indices $0\le j<m$ give one of the following.

* A partition into progressions $(a',b',m')$, each with a sign.
* A default sign with a strictly increasing list of indices at which to change its sign.
* The $m$ signs in order.

The second form with $t$ changes expands into at most $2t+1$ constant pieces by isolating the exceptions. The third uses at most $m$ singletons. An inner progression in the first form maps to the progression $(a+ba',bb',m')$, normalizing the step to one when $m'=1$. One flat list of signed progressions can also be given under a single outer row $(0,1,n)$.

For prescribed reflection extend the independent list by its signed reverse. If $n$ is odd, supply the middle sign and require $\sigma=1$. The independent list may be empty in this case. For exclusion of both reflections use the whole domain and supply two indices, one with an agreeing mirror pair and one with a disagreeing pair. A central site can witness agreement. Check these values and all prescribed sites by locating them in the rows.

### 2. Intersections and moments

In either partition check the parameter ranges, last position, signs and total count. Check disjointness pairwise. For two progressions with starts $a,c$ and steps $b,e$, intersect their closed spans to get $[l,h]$. If $l>h$ or $\gcd(b,e)\nmid c-a$ there is no intersection. Otherwise solve the two congruences for one residue $z$ modulo $q=\operatorname{lcm}(b,e)$. An intersection occurs exactly if
$$
                     l+((z-l)\bmod q)\le h,
$$
where the remainder lies in $[0,q)$. For example $(0,4,2)$ and $(2,6,2)$ have overlapping spans and compatible congruences, but their first common nonnegative residue is 8, outside the overlap. Containment, disjointness and the count prove coverage. A list of changes needs only an increasing-order and range check, and a raw list only its length and signs.

For a progression put $S_h=\sum_{j<m}(a+bj)^h$. Telescoping powers gives the triangular rule
$$
 (h+1)b S_h=(a+bm)^{h+1}-a^{h+1}
       -\sum_{t<h}\binom{h+1}{t} b^{h+1-t} S_t .                  \tag{1}
$$
Sum with the indicated signs. For changes to a default sign $\epsilon$, add the default row once and adjust each exceptional site by $-2\epsilon$ times its powers. Raw signs are summed directly. If $M_h$ are the independent signed sums, the mate contributes
$$
               \sigma\sum_{t=0}^h \binom ht(n-1)^{h-t}(-1)^t M_t .
                                                                    \tag{2}
$$
Add the central contribution when present. For subset targets compare the signed sum with $2y_h-\sum_{i<n}i^h$. For exact order require the additional sum to be nonzero. In particular (2) forces $\sigma=(-1)^k$ for a reflection at exact order $k$, since a signed reversal multiplies the first nonzero sum by $\sigma(-1)^k$.

### 3. Accounting

Let $R$ be the number of outer rows, $Q_j$ the number of inner rows for outer row $j$ (zero for the other forms), and $T$ the number of exceptional and raw entries together. For degrees bounded by a fixed polynomial in $L$, the size and time are bounded by
$$
             \left(1+R^2+\sum_j Q_j^2+T\right)L^{O(1)} .           \tag{3}
$$
Indeed starts, steps and counts take $O(L)$ bits after normalizing singleton strides. The intermediate values in (1)–(2) have polynomial bit length, including sums over all positions. The checks can use repeated sequential scans of the structural fields stored separately from the sign lists. The $T$ entries require one pass for the sums and at most polynomially many passes for specified positions and mirror witnesses. Testing intersections **after** expanding all exceptions would instead risk a quadratic cost in $T$.

A binary encoding can prefix each field by its bit length in unary and each list by its count in binary with the same length convention. Reject out-of-range counts and fields before expanding them. For the stated time bounds one can cap the total work and the counts using the bounds proved below, increasing the constants for a finite initial range. Thus a malformed list need not be read to the end. Verification is exact for every list that passes. No lower bound on $n$ is used in the arithmetic checks.

## Part B. Rounding a mixture of sign patterns

### 1. A local statement

We work in the consecutive coordinate of a single progression of length $M$. A template is a sign word given by at most $B$ constant progressions partitioning $[0,M)$. The following lemma pays for the complexity of each template separately. Taking a common refinement of many partitions could be much more expensive.

Use a polynomial $A$ of degree $r\ge1$ with coefficients in $\{0,1,-1\}$, $A(0)=1$ and $A(1)=0$. Write
$$
      G=\gcd_{1\le b\le r+1} A(X^b) \quad\text{monic},\qquad
      V_i=X^i\bmod G.
$$
Every root of $G$ is nonzero and has order at most $r$, since two of its first $r+1$ powers must coincide. In particular $1\le\deg G\le r$. Work in the power basis, over the integers for integral remainders and over the reals for linear combinations. An odd lift of $v$ is a polynomial with odd integer coefficients on $[0,M)$ and remainder $v$.

Take a prime $\lambda>r$ coprime to every template step. For integers $D\ge\max(2,r,\lambda)$ and $B\ge1$ put
$$
                H=100(D+2+\lceil\log(2M)\rceil),\qquad
                \Theta_r=10^9(r+1)^8.
$$

**Lemma 4.** Suppose $v$ has an odd lift and, for a finite list of templates $f_j$ and some $0<\delta\le1$,
$$
 \begin{aligned}
 W_i&=\sum_j w_j f_j(i),  &w_j&\ge0,\quad\sum_j w_j\le1-\delta,\\
 v-\sum_{i<M}W_iV_i&=\sum_{i<M} e_i V_i, &\sum_i |e_i|&\le E,\\
 M\delta&\ge H^{150}B+\Theta_r E .
 \end{aligned}                                                    \tag{1}
$$
Then some word of signs with remainder $v$ is constant on at most $H^{36}B$ progressions partitioning $[0,M)$.

The empty mixture is allowed. Only the existence conclusion will be used. Reflection in the full problem will be imposed after applying the lemma to pieces of the independent side.

### 2. Refitting on the complement of a small set

We call $\sum|e_i|$ the mass of a representation. A bound $T$ on the mass needed to represent a vector by given columns is equivalent to bounding its absolute value under every real linear functional by $T$ times the maximum absolute value of that functional on the columns. This is separation from $T$ times the convex hull of the columns and their negatives.

For a functional write $u_i$ for its value on $V_i$. Taylor evaluation at the roots of $G$ gives
$$
                u_i=\sum_z z^i P_z(i/M),\qquad
                C=\max_z\|P_z\|_{\infty,[0,1]},
$$
with degrees below the respective multiplicities. Indeed the derivative rows at a root are its phase times falling factorials, and these evaluations together determine the remainder. Take $K=64(r+1)^4$ consecutive blocks with lengths differing by at most one. Suppose
$$
                 M\ge100K(r+1)^4,\qquad
                 |U|\le M/(100K(r+1)).
$$
Use as new columns the sums of $V_i$ in one block and one class modulo any $s'\le r$, omitting $U$. Each $V_i$ has a representation by these new columns of mass at most $8r^2K/M$.

To see this, choose a maximizing root and time for $C$. Use the block containing that time in the partition scaled by $M$, assigning the endpoint 1 to the last block. Average $u_i$ multiplied by the inverse phase of this root over the block, using zero at deletions. The derivative of each $P_z$ is bounded by $2r^2C$ on $[0,1]$ by Markov's inequality [3]. At a given point rotate the derivative to the real axis and apply the inequality to the real part. Freezing the polynomials at the chosen time thus costs at most $4r^3C/K$. Each other frozen phase ratio has order at most $r^2$ and mean zero over a period. The cost on the full block is at most $2Kr^3C/M$. Deletion costs at most $2Kr|U|C/M$. These three losses sum to less than $C/2$ when $C>0$.

The average has modulus at least $C/2$. Its numerator uses at most $r$ new column evaluations with unit complex factors and its denominator is at least $M/(2K)$. Since $\max |u_i|\le rC$, separation proves the mass bound. Using the full block without deletions also gives
$$
                         C\le2\max_{i<M}|u_i|.                    \tag{2}
$$

### 3. Reserving sites for an integral correction

We use Paper XV, Part C, Theorem 3 and its placement in §2, in the unreflected case. Its polynomial is $A$, its length is $M$ and its parameter is
$$
                             \delta_0=H^{150}B/M .
$$
This is rational and at most one by (1). We record the precise consequences needed here.

* There is a union $U$ of at most $H^9$ clipped intervals of radius $H^{110}B$. Within the union there are at most $rH^9$ designated progressions with steps at most $r$, each in its own enclosing interval. These enclosures are disjoint.
* Put signs everywhere except on the designated sites, where we put zeros. Write $S$ for the resulting remainder. If $v-S$ has a real representation on the $V_i$ of mass at most $\delta_0 M/H^{100}=H^{50}B$, the designated sites can be filled to give $v$. Each designated progression receives at most two constant runs.

In fact the copies in XV C (2) give $2H^{65}B$ sites on each such progression. The identity $G\mid A(X^b)$ holds for every nonzero integer $b$ in the Laurent ring. Indeed at each root of $G$ its multiplicity is the minimum over its powers of the multiplicity in $A$. Each copy in XV C (2), given the prescribed coefficient signs or their negatives, contributes one anchor column or its negative. Switching copies therefore changes the total in pairs of anchor columns. The odd lift is the integrality condition in that theorem. The construction of the reserve is independent of the exterior choices.

Now $|U|\le6H^{119}B$, so both size conditions of §2 hold. Restricting $W$ to the exterior loses mass at most $|U|$. Express this loss and the discrepancy in (1) by the new columns of §2. Their combined coefficient sum in absolute value is at most
$$
          8r^2 K(|U|+E)/M\le \delta ,
$$
since $48r^2K H^{119}\le H^{150}$ and $8r^2K\le\Theta_r$. The indicator of a class cut from a block, before deletion, is half the sum of the constant $+1$ and the pattern positive there and negative elsewhere. This pattern needs at most $r+2$ progressions with steps prime to $\lambda$. Allow both signs of these templates and the constant. Restrict them to the exterior just as for the original templates.

Consequently $v$ is the total on the exterior of a convex mixture, filling any unused weight with opposite constants. The total vectors lie in dimension at most $r$. Affine elimination leaves at most $r+1$ templates with the same total. This refitting is why the deleted intervals can be much larger than the mass allowed in the last correction.

### 4. One digital choice at every exterior position

Partition $[0,1)$ into consecutive half-open intervals of lengths given by the new weights. At each exterior index use the template whose interval contains the radical inverse
$$
       \rho(i)=\sum_{t\ge0} i_t\lambda^{-t-1},
             \qquad i=\sum_{t\ge0} i_t\lambda^t .
$$
This is the van der Corput sequence [4]. We need its behavior on progressions.

Let $m$ be least with $\lambda^m>M$, so $m\le H$. Move both ends of a weight interval **up** to multiples of $\lambda^{-m}$. Membership is unchanged since all sampled points lie on the grid. Split the new interval into maximal aligned intervals of lengths $\lambda^{-t}$, $0\le t\le m$. At most two boundary branches continue at each level, giving at most $2\lambda(m+1)$ intervals. Each fixes one residue of $i$ modulo $\lambda^t$ by digit reversal.

On any finite progression in $[0,M)$ of step prime to $\lambda$, this residue has count within one of its proportion. Rounding the two endpoints changes the expected count by at most two. The error for one weight interval is therefore at most $2\lambda(m+1)+2$. Intersecting the progression with a prefix or any class of modulus at most $r$ keeps the step condition, since a nonempty intersection can use the least common multiple of the steps.

There are at most $(B+r+2)(3H^9+1)$ exterior pieces per active template before the digital cuts. Intersect each with its assigned digit residues. These progressions cover the exterior exactly once, since different templates have disjoint digit choices. The number of pieces and the absolute discrepancy of the sign sum from the refitted mean on any prefix in any one tested class are each at most $H^{16}B$. Indeed for either bound we may use
$$
            (r+1)(B+r+2)(3H^9+1)(2\lambda(m+1)+2).
$$

For a row with $\max |u_i|\le1$, equation (2) gives $\|P_z\|_\infty\le2$ and variation at most $4r^2$. Sum by parts within each class modulo the order of $z$. There are at most $r$ roots and at most $r$ classes per root. Thus the exterior discrepancy on the row is at most $r^2(2+4r^2)H^{16}B\le H^{21}B$.

### 5. Filling the reserve

Use the pattern from Paper XV, Part D §3 on the fixed sites of $U$. For the least power of two $p_0>2D^2$ this is $(-1)^{\lfloor2i/p_0\rfloor}$. Sum over the disjoint intervals of the union and subtract the designated progressions. On any such progression of step $b\le r$, including step one, the pattern reverses after $p_0/(2\gcd(p_0,b))$ steps. This is a power of two exceeding $D$. Multiplying that shift by the odd part of the order of $z$ leaves the phase $z^i$ unchanged and still reverses the pattern. Their product has mean zero and period at most $r p_0$. By (2) and partial summation its contribution with $P_z$ is at most $2r p_0(2+4r^2)$ per progression. Summing over the roots, the intervals and the designated progressions gives less than $H^{21}B$.

Keep zeros at the designated positions. By separation the discrepancy $v-S$ now has mass at most $2H^{21}B<H^{50}B$. Apply §3. To describe the result, cut at all the boundaries of the disjoint enclosures. Inside one enclosure of step $b$ the designated class has at most two runs, and the other classes take at most $p_0$ progressions each. Outside the enclosures the pattern uses at most $p_0$ progressions per remaining interval. This and the exterior fit $H^{36}B$, proving Lemma 4.

## Part C. Replacing pieces of a successful sample

### 1. Simultaneous control after conditioning

Let $x_i$ be independent bits on any subset of $[0,n)$, with $\Pr(x_i=1)=p_i$. Suppose an event $\mathcal E$ on these bits has probability at least $e^{-S}$, $S\ge1$. With $A,r,G$ as in Part B take
$$
     H=100(2r+4+\lceil S\rceil+L),\qquad \eta=1/(16\Theta_r).
$$

**Lemma 5.** With conditional probability at least $1-e^{-S}$ given $\mathcal E$, the following assertion holds simultaneously for all increasing progressions $(a,b,M)$ of independent sites. Suppose the $p_i$ there are monotone or for one $p\in[0,1]$ satisfy
$$
                   |p_i-p|\le\eta\min(p,1-p).                     \tag{1}
$$
The bits on this progression can be replaced by bits constant on a partition of it into at most $H^{200}$ progressions while preserving
$$
                      \sum_{j<M} x_{a+bj} X^j \pmod G .           \tag{2}
$$

One can make such replacements on all members of any disjoint collection. Different collections may use different replacements. The event is retained if determined by the untouched data and the preserved remainders. For example, count two and sum five on six positions permit replacing $100001$ by $001100$. The two moments survive but a prescription at position zero would be lost.

For a progression $I$ in the independent domain put $v_I=\sum_{i\in I}\min(p_i,1-p_i)$. Except with probability less than $e^{-2S}$ before conditioning,
$$
        \left|\sum_{i\in I}(x_i-p_i)\right|\le 2(\sqrt{Hv_I}+H)       \tag{3}
$$
for every $I$. Indeed for $0<t\le1$ either signed exponential moment of the centered sum is at most $\exp(t^2v_I)$ by independence and $e^z\le1+z+z^2$ on $[-1,1]$. Take $t=\min(1,\sqrt{H/v_I})$, using one at zero. Each side costs at most $e^{-H}$. There are at most $2n^3$ progressions counting singletons once, and $4n^3e^{-H+S}<e^{-S}$. Dividing by the probability of $\mathcal E$ proves the conditional estimate. We use independence only before conditioning. In particular every prefix on a residue class in a later local coordinate is already covered by (3).

### 2. Nearly constant probabilities

Fix an outcome satisfying (3). Assume (1), put $m=\min(p,1-p)$ and $\mu=Mm$, and choose the nearer constant bit to $p$, breaking a tie arbitrarily. The expected number of exceptions and $v_I$ are both at most $2\mu$. If $\mu\le H^{160}$, equation (3) bounds the actual exceptions by $4H^{160}$. Keep the sample, cutting before and after each exception. This also works when all probabilities are within $1/n$ of the same endpoint, since then the expected count and $v_I$ are at most one.

Otherwise take $V_j=X^j\bmod G$ and
$$
              v=\sum_{j<M}(2x_{a+bj}-1)V_j,\qquad W_j=2p-1 .
$$
The sample gives the odd lift. The constant $W$ uses one template of weight $1-2m$. To bound the discrepancy take any functional with row $u_j$ satisfying $\max_j|u_j|\le1$. Part B §2 applies since $M>H^{160}$. For a root $z$ and one class modulo its order every prefix sum of $x_{a+bj}-p_{a+bj}$ has magnitude at most $2(\sqrt{2H\mu}+H)$ by (3). The phase is constant on the class. Summing by parts with $P_z$ as in Part B §4, and charging the difference $p_i-p$ against the full row just once, gives
$$
 \begin{aligned}
 \left|\sum_{j<M}(2x_{a+bj}-1-W_j)u_j\right|
 &\le4r^2(2+4r^2)(\sqrt{2H\mu}+H)+2\eta\mu\\
 &=E .
 \end{aligned}                                                    \tag{4}
$$
Thus the discrepancy has a representation of mass at most $E$. Use a prime $r<\lambda\le2r$ by Bertrand's postulate, including 2 for $r=1$, and take $D=2r$, $B=1$ in Lemma 4. Its size parameter is at most $H$. Since $\Theta_r\le H^{10}$ and $\mu>H^{160}$,
$$
 \frac{H^{150}+\Theta_r E}{\mu}
 \le H^{-10}+24H^{14}(\sqrt2 H^{-79.5}+H^{-159})+1/8<2 .
$$
This fits the available $2mM$. Lemma 4 yields at most $H^{36}$ constant progressions. Converting the signs back to bits preserves (2) since the quotient by the monic polynomial is free over the integers and multiplication by two is injective.

For a monotone sequence split first at one half and at distance $1/n$ from either endpoint. Outside the endpoint tails put the distance to the nearer endpoint into geometric bins of ratio $1+\eta$. Each nonempty bin on either side is a consecutive interval of local indices. For (1) choose $p$ on that side at the smaller endpoint distance of the bin. For $n>2$ there are at most $4+4\eta^{-1}\ln(2n)$ pieces since $\ln(1+\eta)\ge\eta/2$. For $n\le2$ use singletons. Translation back from each bin multiplies the local difference polynomial by a monomial. The total including all cuts fits $H^{200}$, proving Lemma 5.

### 3. Perturbations on reserved runs

We also need a version for the probabilities in the joint moment experiment. Throughout this application $r,S$ are bounded by polynomials in $L$. In local coordinates on a run of $M$ sites suppose
$$
 p_i=p+\sum_j c_j g_j(i),\qquad
 \sum_j|c_j|\le m/2,\qquad m=\min(p,1-p),                         \tag{5}
$$
where each $g_j$ is a convex combination of sign templates with at most $L^{O(1)}$ pieces and steps at most $L^{O(1)}$. These are **local** steps. The number of templates before taking a convex combination need only be finite.

Under the same event (3) the sample on this run admits a replacement preserving (2) with $L^{O(1)}$ progressions. Indeed take the actual signed expectations $2p_i-1$ as the mixture, negating templates for negative coefficients. Its total weight is at most $|2p-1|+2\sum |c_j|\le1-m$. Pick a prime larger than $r$ and the local steps, still of polynomial size in $L$. No coprimality with the physical step of the run is needed.

Take $H_*$ polynomial in $L$ dominating $H$, the size parameter of Lemma 4, $\Theta_r$ and the number of pieces per template. With $\mu=mM$, both the expected exception count and $v_I$ are at most $2\mu$. For $\mu\le H_*^{160}$ keep the sample with at most $4H_*^{160}$ exceptions. Otherwise the proof of (4) has no $2\eta\mu$ term, since we used the full expectation. The guard is met because
$$
 H_*^{151}+\Theta_r\,4r^2(2+4r^2)(\sqrt{2H_*\mu}+H_*)\le\mu .
$$
Thus Lemma 4 applies with $\delta=m$. The sum of absolute coefficients in (5) controls the template weights. A sup norm bound on an unspecified perturbation alone would not give that representation.

### 4. Which data to preserve

To keep ordinary moments below degree $d$ it suffices to take $r=O(d^2\log(2d))$. On $m_0=\lceil C d^2\log(2d)\rceil$ sites, the first $d$ subset sums of powers have at most $(1+m_0^d)^d<2^{m_0}$ possible lists for a large absolute $C$. Subtract the polynomials of two colliding subsets, remove the initial monomial and choose the sign so the constant term is one. This gives $A$ with $(X-1)^d\mid A$. Every dilation retains that divisibility, hence $(X-1)^d\mid G$. This existence argument, also used in Paper XII, Part E, imposes no efficient search requirement on the reader.

Each local replacement now preserves the first $d$ ordinary moments. Under $i=a+bj$ the powers of $i$ are linear combinations of those of $j$, including for reversed progressions. A disjoint collection therefore keeps all the requested full moments if they are determined by these readings and the untouched sites. This is the only place where we need the event to survive replacement.

## Part D. All feasible equal splits

### 1. The input from the arithmetic certificate

Start with any solution. Set $d=k$ in the weak problem and $d=k+1$ for exact order, retaining the witness's actual nonzero signed moment in degree $k$ in the latter case. Fix two mirror pairs from the witness if both reflections are forbidden. All prescribed sites are kept literal. Positive order forces even length.

We use the following specific facts from Paper VIII, Part D. They come from the construction and the probability estimate in its proof. In particular the means must be the same ones for which that estimate is proved.

* By VIII D §2, eventually $d\le4L^2/s$. Indeed for an odd prime with $p^k>n^{p-1}$, the norm at a primitive $p$th root forces vanishing there. The norm is divisible by $p^k$ and bounded above in modulus by $n^{p-1}$. Reducing modulo two gives $p\mid n$ since the all-ones polynomial must vanish at a primitive $p$th root. If $k>4L^2/s-1$, all odd primes through $2L$ qualify eventually, and their product exceeds $n$ by the prime number theorem [6].
* Put $\kappa=2^{-40}$ and $\alpha=2^{-1500}$. By VIII D §§3, 7–9 and the first paragraph of §13, there is a partition into at most $2^{10\kappa L}$ outer rows, of which some are regular progressions. The remaining rows carry raw bits or predictions with sorted exceptions, using at most $n2^{-\alpha L/2}$ individual entries in total. The regular rows are whole runs. Cuts which led to predictions took out the entire affected pieces, before expanding their errors. For reflection the independent domain is the first half.
* If regular rows are present, VIII D §9 and VIII E §6 supply initial bit means on them. Each run has only $O(d+1)$ constant pieces. In fact maximizing one additional moment on a successful box forces an endpoint of the box according to a degree-$d$ monic polynomial, apart from at most $d$ ties. The initial means match the ordinary moments of the original bits in each terminal group. In the first pass the successful runs have margin $\delta_1=2^{-\lfloor2\alpha L\rfloor}$ and furnish the reserve for adjusting these means. Where the first pass used predictions, a second pass starts again on whole pieces to reduce the errors outside the reserve. If the first reserve was too small the literal-only description already suffices.
* On the reserved runs use the correction of VIII D §§10–11. It preserves all the run's ordinary moments below $d$. In VIII D (34) the sum of absolute coefficients per run is at most $\delta_1/2$. Only the resulting means, with this same correction, are used in the probability experiment.

To check the last input against Part C (5), take one constant initial piece of a marked run with bit mean $p$. Then $\min(p,1-p)\ge\delta_1$. Each function in (34) is either a Legendre polynomial on the rescaled run or a normalized power $(i/n)^j$ times a residue indicator modulo a prime bounded by a polynomial in $L$. Both are bounded by one in absolute value, using the usual normalization at one for the Legendre polynomials [7]. A function $g$ in $[-1,1]$ is the expectation of the sign positive where $g\ge t$, for uniform $t$ in $[-1,1]$. On a finite domain there are only finitely many different templates. For a Legendre polynomial, separating the equality points if necessary gives at most $2d+3$ ordinary intervals by the root bound. A constant function has a constant template. For an indicator times a power, split into the local residue classes first. The preimage of a physical residue modulo a prime is empty, the entire run or a single local class. Thresholding on each such class again gives polynomially many progressions with polynomially bounded local steps. Reversing the run or complementing its bit means preserves the argument. This proves (5) with the required template bounds.

### 2. One experiment

Use the final independent means of VIII D §12 on the **whole regular part**, including both passes. Under reflection randomize only the first half. The mate of a bit is the bit itself or its complement, as prescribed. Include the literal data in the requested ordinary moments. The probability of exactly the required bit moments through degree $d-1$ is at least
$$
                          2^{-1-d(d+2)L}.                          \tag{1}
$$
This is the bound following VIII D (35). The integral substitute there agrees with the means in the ordinary moments by (24). The prime corrections in (9) center the small Fourier phases. Under reflection the two terms in that congruence have equal integral pairings after the factor of two for conversion to bits. Thus the independent half also has integral pairing. This is a joint statement. The experiment need not hit the separate means' moments on each run.

Set $S=2+d(d+2)L$ so $e^{-S}$ is below (1). Choose the relation of Part C §4 and one successful outcome satisfying Part C (3). Use all the constant initial pieces simultaneously, applying Part C §2 on the unmodified pieces and §3 on the modified ones. This costs $L^{O(1)}$ progression pieces per regular row. Each replacement preserves the **sample's** moments on its own piece. Affine substitution, and Part A (2) for folded words, therefore retain the full moment vector, including the last reading for exact order. No auxiliary prime congruences are required of the finished word.

### 3. Size and time

The literal rows stay unchanged. Each regular row has a polynomial-size inner list. Mirroring and expanding the exceptions would give at most
$$
                 \big(2^{10\kappa L}+n2^{-\alpha L/2}\big)L^{O(1)}
$$
constant progressions. For verification keep the grouped format. By Part A (3) the cost is at most
$$
                 \big(2^{20\kappa L}+n2^{-\alpha L/2}\big)L^{O(1)} .
$$
Both estimates are $O(n^{1-c})$ with $c=\alpha/10$. For the finitely many smaller lengths one can use all the signs. For an input order beyond the necessary bound reject after reading the request, allowing the direct degree bound $k<n$ on the finite initial range. This proves Theorem 1 without using a comparison between the number of solutions and the size of the partition.

## Part E. Many solutions

Here we prove Theorem 2. A loss in the first predictions, even the small fraction in Part D, could already exceed our whole budget. We retain a large set of successful runs once and start over on **all** the remaining pieces. The new runs can have very large steps in the original coordinates. We will compare each one with a long reference run, measuring the leading difference in the short run's own variable.

### 1. Two kinds of blocks

Fix a sufficiently large power of two $a$ before letting $L\to\infty$. Use $o_a$ for this limit. Throughout this part take $d=k+1$, preserving the actual last reading even for order at least $k$. As before, $d\le4L^2/s$ eventually. Use
$$
 \begin{aligned}
 \kappa&=a^{-10},\quad \tau=a^{-100},\quad
 u=\tau^2,\quad \gamma=\tau^4,\quad\alpha=\tau^{10},\\
 J&=4\lfloor L/(4a)\rfloor,\quad U=\lfloor J/2^{15}\rfloor,\\
 A&=\lceil128d/J\rceil,\quad D=2^{22}a/\tau .
 \end{aligned}                                                     \tag{1}
$$
Take the power of two $B=2^g$ in $[2^{30}aL,2^{31}aL)$ and $V=\operatorname{lcm}(1,\ldots,B)$. For primes $p\le B$ put $t_p=k\log p/((p-1)L)$. Put a prime in the set $\mathcal S$ of step primes exactly if $p\le\tau L$ or $t_p$ is within $\gamma$ of a positive integer, including equality. All others form $\mathcal P$. For $p\in\mathcal P$,
$$
 p^2>B,\qquad r_p=\lfloor t_p\rfloor<D,\qquad t_p\le r_p+1-\gamma .
$$

Write $Y_j=2^j$, $w_j=g-j+24$ for bands $Y_j/2<p\le Y_j$, $1\le j\le g$. If $\mathcal S_j$ is the part of $\mathcal S$ in band $j$, then with an absolute constant
$$
 s\sum_{j=1}^g w_j^2|\mathcal S_j|
       \le C\tau(1+\log a)^2 L+o_a(L).                             \tag{2}
$$
Below $\sqrt L$ use the trivial count. From there through $\tau L$ use $O(Y_j/j)$ primes per band. Summing downwards from the top of this range gives the claimed cost since the weight starts at $O(1+\log a)$ and increases by one per band. Above $\tau L$ pass to a subsequence $ks/L^2\to x$. Then $t_p=xL/p+o_a(1)$ uniformly. The limiting intervals for $p/L$ have total length $O(\gamma)$, by summing $x/(h-\gamma)-x/(h+\gamma)$ over positive integers $h\le D$. For $x=0$ the condition eventually fails throughout this range. Use the prime number theorem on fixed enlargements of these intervals, then let the enlargements shrink. Here all $w_j=O(1+\log a)$. This proves (2) along every such subsequence.

Take a solution and keep the literal sites required in Part D. The remaining construction uses runs $I$ in original positions $i=z_I+m_I t$, $0\le t<l_I$, with all steps supported on $\mathcal S$. A bit mean of margin $\delta$ belongs to $[\delta,1-\delta]$. The two kinds of blocks we seek are as follows.

* The first has regular set $H$, including mates under reflection, with initial margin $\delta_1=2^{-\lfloor2\alpha L\rfloor}$. It will support the entire correction, losing at most half this margin. We require
$$
 |H|\ge n2^{-\alpha L},\qquad m_I\le2^{3\kappa L},\qquad
 m_I l_I\ge n2^{-uL}\quad(I\subset H).                              \tag{3}
$$
* Each later block is in the consecutive coordinate of an ambient progression of length $m\ge2^J$. In this coordinate require step at most $2^U$, $l_I\ge m2^{-U}$ and margin $2^{J/4}/m$. No correction is made here.

We need initial means matching the original bit moments through degree $d-1$ on each terminal group within a block. All literal data will be actual bits. For a prescribed reflection use the independent side and extend the construction by reflection or complementation. When both reflections are forbidden the two exposing pairs can vary with the solution.

### 2. Local splitting rules

We specify the parameters for the construction of Paper VIII, Part D §§6–9, since both the available length and the set of primes have changed. All the tests in a block are in its **local** coordinate. For the first take ambient length $m=n$. By (3), $3\kappa L+uL<U$ eventually, so the same lower bound $m2^{-U}$ for a run length and upper bound $2^U$ for its step suffice in both cases.

Use $H_j=\lceil JY_j/(2^{16}j)\rceil$, $W_j=a s w_j$ and the following digits from VIII D (20) with $J$ in the denominator. For $p\in\mathcal S$ write $j(p)$ for its band, $u_p=\lfloor\log p\rfloor$ and put
$$
 \begin{aligned}
 z_p&=\begin{cases}
 2a/u_p & u_p<a,\\
 2^{1-\lfloor u_p/a\rfloor} & u_p\ge a,
 \end{cases}
 & h_{jp}&=\lceil W_j/u_p\rceil,\\
 b_p&=4h_{j(p),p}+
 \left\lceil\frac{2^{16}d z_p(1+u_p)}{J(p-1)}\right\rceil,
 & D_j&=\prod_{p\in\mathcal S,\ p\le Y_j}p^{b_p}.
 \end{aligned}
$$
With $D_0=1$, the descent modulus is
$$
 T_j=(D_j/D_{j-1})\prod_{p\mid D_{j-1}}p^{4h_{jp}},
 \qquad \log D_g\le \sum_j\log T_j\le\kappa L .                     \tag{4}
$$
Indeed $h_{jp}\log p\le3W_j$, so the repeated charges and ceilings cost $O(a\tau(1+\log a)^2L)+o_a(L)$ by (2). The extra digits cost $O_a(d/J)=o_a(L)$ by convergence of $\sum_p z_p(1+u_p)\log p/(p-1)$ for fixed $a$.

Here are the features of the splitting procedure used below. Start at level $g$. Descend from level $j$ on all residue labels modulo $T_j$, using consecutive coordinates in the lower calls. At a node of level $j>0$, collect the returned regular runs in a coordinate $y$ in an interval of at most $m$ integers. The steps $M_I$ in $y$ have prime factors among those of $D_j$, are divisible by $D_j$, and have exact depth $b_p$ at primes of band $j$. These properties follow from $D_j\mid T_jD_{j-1}$ and the absence of the new primes below. The following are the local requirements.

1. Use $w_j$ determinant interpolation stages of VIII C §5 and VIII E §4, with interpolation bound $4d$ on the integers of each group hull. After each grouping split into pieces as in VIII D (22). A piece has a common residue $r$ modulo $G$, with $G$ dividing all its steps and $\log G<W_j$. In $y'=(y-r)/G$ each step is divisible by $p^{h_{jp}}$ for every $p\mid D_j$. For one reference run in the piece, choose for each such $p$ a set of $d$ starts of runs of depth at most the reference depth at $p$, distinct modulo $p^{h_{jp}}$ in $y'$. The maximum valuation $B_p'$ of their Lagrange denominators satisfies
$$
                   \sum_{p\mid D_j} B_p'\log p
                     \le dY_j\lceil s^{5/6}\rceil/j .               \tag{5}
$$
2. In each final piece use VIII C (14) in $y$ for each run and band prime $p\in\mathcal S_j$. Thus $d$ sample starts agree with that run on a prefix of $r'<h_{jp}$ low base-$p$ digits and are distinct modulo $p^{h_{jp}}$. After removing the prefix each Lagrange denominator loses at most $d z_p$ digits at $p$.
3. At level zero use $1+\lceil\log d\rceil$ unit-step grouping stages in each cell, as in VIII D §9. For the terminal groups use the box test of VIII E §6 for the chosen margin. Success supplies the required means, constant on $O(d+1)$ pieces per run as in Part D. A failure permits cuts and predictions described below.

For the first two requirements use the splitting and removal proof of VIII D §§7–8. A move takes out **whole lower calls** on a residue class with modulus dividing $T_j$ and $D_j$, and processes their original sites at level $j$ in the projected progression. Resolve overlaps in order of removal. The new outputs do not reenter the old collection. This preserves the lower tests on surviving calls and permits holes only as unions of whole labels. In particular at a stop a split modulo $D_j$ gives whole progressions. Only final surviving outputs are counted in a block.

We detail the uniformity of the move estimate. A move has log modulus between $W_j$ and $4W_j$. The construction for (5), given in VIII D §7 for its condition (22), uses $g=s+O_a(1)$, $W_j=O_a(s^2)$ and $d\le4L^2/s$. Its rich prefixes give loss $O(d s^{2/3})$ bits at small primes and $O_a(d/s^3)$ at large ones. Up to $Y_j/s^5$ exceptional large primes cost at most $3dW_j$ each. These fit (5). On failure, continuing splits charge at least $s^{2/3}$ bits of modulus with $O(s^{1/3}+\log s)$ bits of choice. The simultaneous cover at many large primes uses lists of $\lceil 2W_j/s^{1/3}\rceil$ primes, with $O(s)+o_a(W_j)$ bits of choice by the union bound there. The digits in (4) cover each resulting label. With the determinant restarts and the final prefix test, VIII D §8 thus gives at most
$$
                2^{128 W_j/a+o_a(W_j)}\le2^{256 W_j/a}             \tag{6}
$$
projected children per node, uniformly in $j$. Here $a$ is fixed, so the error term is eventually smaller than $128 W_j/a$. We verify the mathematical consequences of the tests in §§4–6.

### 3. Obtaining the reserve and restarting

**First pass.** Stop a path when the product of its projection moduli first reaches $2^{\kappa L}$, excluding ordinary descents. By (4) and $\max W_j=O_a(s^2)$ even a last overshoot and a full residue split at a stop give steps at most $2^{3\kappa L}$ eventually. A path is named by its descent labels, projected child numbers and any final split label, with two extra bits per step. The labels cost at most $2\kappa L+O_a(s)$ bits, the projection choices at most $(\kappa L+4\max W_j)/8$ by (6) for sufficiently large $a$, and the extra cost is $o_a(L)$. Thus $2^{5\kappa L}$ nodes suffice.

Weight a path by the reciprocal of its step times the square root of the product of its projection moduli. Descents together preserve weight. At level $j$ the relative weight of all immediate projections is at most $2^{-3W_j/8}$ by (6). The product of the geometric sums over levels stays bounded. As in VIII D §8 one may continue a stopped path formally by descents alone for this count. A stopped progression contains at most twice $n$ divided by its step. Thus the number of stopped sites is $O(n2^{-\kappa L/2})$.

In each surviving level-zero cell, remove prescribed sites and retain runs with $m_I l_I\ge n2^{-uL}$, testing only the first box of VIII D §9 with our $\delta_1$. On failure the separating polynomial is normalized to sup one on the group. Cut where its absolute value is at least $2^{-\alpha L}$, using its predicted bit there. The error count is less than $2^{\alpha L}\delta_1$ times the size of the group by VIII E (E14). The cut halves the terminal determinant if the group persists. With $O(s)$ determinant stages, polynomially many versions and groups per stage, and $O(d+1)$ new intervals per cut by the polynomial root bound, there are $2^{O(s^2)}$ cuts and pieces per cell. Before removing prescribed bits each surviving cell of step $m_I$ has at least $n/(3m_I)$ sites, so the sum of reciprocal cell steps is at most three. Short runs thus have total length at most $n2^{-uL+o_a(L)}$. All first predictions together have at most $n2^{-\alpha L+o_a(L)}$ errors, summing the group sizes first within each cell.

Take all the surviving successful runs for $H$, including mates as required. If the size test of (3) fails for this word, keep the predictions and give a constant on stopped, short and successful pieces. Restore any fixed signs separately. This describes the word with at most $n^{7\kappa}$ constant progressions and $n^{1-2\alpha/3}$ individual changes for large $L$. If the test fails for every starting word, then
$$
             \ln Z\le O\big((n^{7\kappa}+n^{1-2\alpha/3})L\big)
                    < n^{1-\alpha/2} .
$$
This count permits different last readings and mirror witnesses for different words. The hypothesis of Theorem 2 therefore gives a word passing (3).

**Restarts.** Keep $H$ and its tests. The remaining independent sites, apart from prescribed bits, lie on at most $2^{6\kappa L}$ disjoint whole progressions by the preceding counts. Use the cut pieces **before** restoring errors, and the full residue splits at stops. Forget the predictions there.

Start anew in the consecutive coordinate of each such progression, as in VIII C §§7–8. An outer interval of length below $2^J$ is given literally. In one of length $m\ge2^J$ use the same cutoff $m2^{-U}+1$ at every internal level. On entry below this cutoff, split into full progressions modulo the current $D_j$ and defer them. Otherwise use §2. At level zero defer short runs initially and after cuts, with the same cutoff. The one extra site ensures that the step of a retained run is at most $2^U$. Use margin $2^{J/4}/m$ and cut at $2^{-J/16}$, incurring fewer than $2^{5J/16}$ literal errors per cut. A move at a higher level removes all the affected lower calls, including any deferred outputs and literals. Only deferred pieces of surviving calls start fresh outer intervals. This gives exactly the later blocks of §1.

In one outer interval, a projection costs at most $256 W_j/a$ bits of child choice and reduces log ambient length by at least $W_j-1$. There are at most $U+O(1)$ bits of decrease before the last overshoot, so the sum of $W_j$ over projections is at most $2U+\max W_j$. Descents and an exit split cost at most $2\kappa L+O_a(s)$ bits. Including the step types, the code has length $O(L/a^2)$ with an absolute constant for sufficiently large $L$ depending on $a$. The $2^{O(s^2)}$ base pieces per cell fit the same log bound. Each outer restart reduces log length by at least $U-1$, giving depth $O(a)$. Including the initial split, individual exceptions and up to $2^J$ terminal bits per outer node, the number of pieces and literal entries is therefore
$$
                               2^{O(L/a)} .                         \tag{7}
$$
This has an absolute exponent constant. We only need the resulting pieces and means, with no record of the splitting history.

### 4. Small Fourier phases

Take independent bits with the means of §1, allowing the stated correction on $H$. The particular correction will be chosen in §7. Let $b_i$ be the original bits of the selected word, $w_i$ the final means, with both equal to the actual bits on literal sites. For the probability of hitting the original ordinary bit moments use the finite Fourier test of VIII E §1 with modulus $N=2^{(d+2)L}$. It exceeds any possible difference from a target. A character is a polynomial $P_0(i)$ of degree below $d$ with coefficients of denominator dividing $N$. Put $P=P_0$ or, under reflection, $P(i)=P_0(i)+\sigma P_0(n-1-i)$. The exponent divided by $2\pi\mathrm i$ is $\sum_i P(i)(x_i-b_i)$ over independent regular sites. Write $\theta_i$ for the representative of $P(i)$ in $[-1/2,1/2)$.

The sum of absolute contributions before averaging from characters of energy
$$
 \sum_i w_i(1-w_i)\theta_i^2 > E_0=1+d(d+2)L
$$
is less than $1/2$. Indeed each product has modulus bounded by the exponential of minus eight times its energy. For all remaining characters, VIII E (E2) gives on every run, including mates,
$$
            |\theta_i|^2\le 8L^{36}E_0/(l_I\delta)
                  \le\xi^2,\qquad \xi=2^{-J/10}.
$$
Here $l_I\delta\ge2^{J/4-U}$ using the run's own final margin, even on $H$.

Write $\Delta_b$ for forward difference with stride $b$, $\Delta=\Delta_1$. By VIII E §2 and VIII C §2 the phases on a run have an extension
$$
                 f_I(i)+\sum_{p\le B}R_{I,p}(t)
                         \equiv P(i)\pmod1,\quad i=z_I+m_I t,       \tag{8}
$$
equal to $\theta_i$ on the run and satisfying the congruence for every integral $t$. Here $f_I$ is an ordinary polynomial of degree below $d$. For each prime the terms of $R_{I,p}$ are powers of nonidentity roots of order $e=p^j\le B$ times polynomials of degree below
$$
                a_e=\left\lfloor\frac{32d\log p}{J\phi(e)}
                     \right\rfloor<A .
$$
In particular $a_p<D$ for $p\in\mathcal P$. To check the scales in that argument, its first bound on the totient times multiplicity is $96d\log(L^{12})/J<B/2$. In VIII E (E7) the other nonidentity orders then contribute $O(d\log^2 L/J)$, giving the displayed prime-power bound and $O(d\log^2 L/J^2)$ for totient times multiplicity at mixed orders. Applying (E7) again at a mixed order, the mixed terms cost $O(d\log^3 L/J^2)=o_a(J)$ and the at most two prime-power neighbors cost $O(d\phi(e)/J)=o_a(J\phi(e))$, since $d/J^2=O_a(1/s)$. This excludes mixed orders.

The common period $V$ can exceed a run. Use the separate-frequency Gram estimate of VIII D §4. In shifted orthonormal Legendre coordinates on the run hull the empirical Gram entries differ from the identity by $L^{O(1)}/l_I$, by frequency separation $\gg B^{-2}$ and summation by parts. The dimension is polynomial in $L$ for fixed $a$, so every coefficient polynomial in (8), including the ordinary one, is bounded on that hull by $L^{O(1)}\xi$.

In local time $\Delta^d R_{I,p}$ is integral by comaximality of the different prime-power annihilators as in VIII D §4. Its clearing rule (12) says for a component $R$ at prime $p$ that
$$
 \Delta^h R\text{ integral}\quad\Longrightarrow\quad
     p^{\sum_j a_{p^j}+\lfloor(h-1)/(p-1)\rfloor}R
        \text{ integral},\qquad h\ge1.                              \tag{9}
$$
The rule also works over rationals integral at $p$. The first loss in bits satisfies
$$
          \sum_{j\ge1}a_{p^j}\log p
             \le 32(d/J)(\log p)^2 p/(p-1)^2=O_a(1+L/s),
$$
taking absent multiplicities as zero. Thus values in local time have only $p$-power denominators and $P-f_I$ has rational coefficients.

### 5. Comparing in the shorter variable

For $p\in\mathcal P$, rewrite $R_{I,p}$ as $R^{\circ}_{I,p}(i)$ using the inverse of $m_I$ modulo $p$ on the characters and the ordinary affine change on their polynomial coefficients. We prove that
$$
      R^{\circ}_{I,p}=R_p\quad\text{for all regular runs},\qquad
                   K\Delta^d R_p\text{ is integer-valued}            \tag{10}
$$
for one $K$ with $\log K\le100D\alpha L$. The difference in (10) is in original time. Use one fixed reference run $*$ in $H$. This is important because the step of a later ambient progression need have no small bound in original time.

**Samples in the reserve.** For $q\in\mathcal S$ let $e_q$ be the lower median of $\nu_q(m_I)$ over sites of $H$, where $\nu_q$ is the $q$-adic valuation. Then $\sum e_q\log q\le6\kappa L$ by averaging twice the log step in (3). For $t'=d$ and separately for $t'=D$ choose $t'$ distinct sites for each $q$ with depth at most $e_q$ such that the largest valuation $E_q(t')$ of a Lagrange denominator satisfies
$$
          \sum_{q\in\mathcal S} E_q(t')\log q\le100t'\alpha L .
$$
Indeed the proof of VIII D (14) uses only the density in (3) and $\sqrt B=o_a(L)$. For two uniform sites the mean log of the $\mathcal S$ part of their difference, counting equality as zero log, is at most $(2\alpha+o_a(1))L$. This follows by bounding the mean square root of that part by $1+(2n/|H|)\prod_{q\in\mathcal S}(1-q^{-1/2})^{-1}$. For each prime draw $2t'$ different sites of the eligible half and retain the $t'$ with least sums of pair valuations, using a draw with total at most its expectation as in that proof. Put $K=\prod_q q^{E_q(D)}$, or take $K=1$ if $\mathcal P$ is empty.

**High ordinary coefficients.** If all components at primes in $\mathcal P$ are absent, (10) already holds. Otherwise $d\gg_a L^2/s$ by the multiplicity bound. Put
$$
                 h=\max(A,\lceil\tau d/(2^{18}a)\rceil).
$$
Suppose the largest differing degree of $f_I-f_*$ over all runs is $v\ge h$, and take a pair attaining it. Write $b=v+1$. Every ordinary discrepancy disappears after $b$ differences. We claim the log denominator of the leading term of the difference **in the variable $t$ of $I$** is at most
$$
 \begin{aligned}
 &O(b\kappa L+bs|\mathcal S|)+100d\alpha L\\
 &\qquad{}+O\big(\log(d!)+A\log V+As\pi(B)\big)<bJ/8 .
 \end{aligned}                                                    \tag{11}
$$
Here $\pi$ counts primes and the constants in the two $O$ terms are absolute.

* At primes outside $\mathcal S$ every step is a unit. By (8), $\Delta_{M V}^A(P-f_I)$ is integral on the extended run when $m_I\mid M$. Approximate $M=1$ and any integral site by such multiples and run sites modulo arbitrarily high powers of the prime. Rational polynomials preserve these limits. Subtract the reference expression and take $v-A$ more unit differences. This clears the leading denominator in $i$ by $v!V^A$. Composition into $t$ only multiplies the leading coefficient by an integer.
* At $q\in\mathcal S$ use $\Delta_{q^{e_q}V}^b(P-f_*)$ on the $d$ chosen sites. At each one replace $*$ by that site's run, since the low discrepancy disappears. Approximate $q^{e_q}$ by multiples of its step at $q$. This gives $q$-integral values. Interpolation and inversion of the differences by VIII E (E8) bound the common coefficients of $P-f_I$ in degrees at least $b$ by loss $E_q(d)+b(e_q+6s/\log q)$ digits. Integral translation and scaling preserve this bound.
* In local time $\Delta_V^A(P-f_I)$ is integer-valued. In degrees at least $A$ the loss for $P-f_I$ is at most $\nu_q(d!)+6As/\log q$ by binomial expansion and (E8). Keep $I$ in local time. For $*$, expand first about $z_*$ in original time. In degrees from $A$ through $v$ the additional cost is at most $b\nu_q(m_*)$. Higher coefficients about $z_*$ already have the common bound. Translation back and substitution $i=z_I+m_I t$ have integral coefficients.

This proves the first bound of (11). The last $O$ term is $o_a(dL)$, using $\log V=O_a(L)$. Now use (2), $b\ge h$ and $d\alpha L/(bJ)=O(a^2\alpha/\tau)$ to get the strict inequality for large fixed $a$.

On the hull of $I$ only the reference requires extrapolation. From its span in (3), interpolation costs at most $2^{2duL}$ eventually, since $d$ grows and the ratio of lengths is at most $2^{uL+1}$. The local polynomial already has the Gram bound. Taking a top difference in $t$ with stride $\lfloor l_I/(2v)\rfloor$ bounds the leading magnitude by
$$
                      2^{2duL+1}(8d/l_I)^v .
$$
As $l_I\ge2^{J-U}$ and $2duL<hJ/100$, this contradicts (11). Thus the ordinary coefficients agree from $h$ up.

**Residues at an unused prime.** Fix $p\in\mathcal P$. Each rescaled component is polynomial of degree below $D$ on each residue modulo $p$. As in VIII D (17), approximate any original site on its extended progression at $p$ and any unit stride by multiples of its step. The residues are fixed once the precision is high enough. Since other components have denominators prime to $p$, (8) gives
$$
                R^{\circ}_{I,p}\equiv P-f_I
                    \pmod{\mathbb Z_{(p)}},\qquad
                \Delta^dR^{\circ}_{I,p}\in\mathbb Z_{(p)}
$$
on integers, where $\mathbb Z_{(p)}$ denotes $p$-integral rationals. A difference of two rescaled components therefore has $p$-integral $h$th differences. By (9) its values at $p$ cost at most
$$
                    D\log p+h\log p/(p-1)<J/100
$$
bits to clear. Here $p>\tau L$, $d\le4L^2/s$ and $a$ is fixed. At all other primes outside $\mathcal S$ the values themselves are integral at the prime by approximation with the label modulo $p$ held fixed. On a given residue $r$ the further coefficient cost in the variable $(i-r)/p$ is at most $\log(D!)$ by integer-valued interpolation.

Suppose two components differ. Take $v$ maximal over all residues and pairs $I,*$ and put $b=v+1\le D$. For a pair and residue $r$ attaining this maximum write $t=t_0+py$ with $0\le t_0<p$ giving residue $r$ at $y=0$. Since $(i-r)/p$ has integral affine coefficients in $y$, this adds no loss at the primes just considered.

At $q\in\mathcal S$ take $b$ differences of stride $q^{e_q}$ of the polynomial with residue $r$ frozen. At each of the $D$ selected sites one can use its own run's polynomial, since the differences kill all discrepancies. The site itself need not have label $r$. Approximate it at $q$ by a site on its extended progression with label $r$ modulo $p$, and the stride by multiples of its step and $p$. The depth bound permits both approximations. The resulting differenced values are $q$-integral, since the original local values have only $p$-power denominators. Interpolation and (E8) give loss at most $E_q(D)+b(e_q+\log(2D)/\log q)$ digits for the common high coefficients. In low degrees the polynomial of $I$ already uses $y$, so the loss is at most $\nu_q(D!)$. For $*$, expanding about a site of that residue costs at most $\nu_q(D!)+v\nu_q(m_*)$ through degree $v$. Use the common bound above $v$ before translating back. The log denominator of the leading difference in $y$ is at most
$$
     J/100+\log K+12\kappa bL+b\pi(B)\log(2D)+O(\log(D!))<bJ/20 .   \tag{12}
$$
Here $\pi(B)=o_a(L)$, $D$ is fixed and $D\alpha$ is small compared with $1/a$.

The local Gram bound and extrapolation of the reference alone give leading magnitude at most $2^{-J/12}(16Dp/l_I)^v$. Indeed the degree on a residue is below $D$, the reference loses at most $2^{2DuL}$ up to fixed and polynomial factors, and $2DuL<J/100$. Use a top difference on the residue if $v>0$. This contradicts (12), also for $v=0$.

Now the residue polynomial is common. The same approximation at the $D$ sites with **no** differencing gives $q$-integral values at those sites for every frozen label. Interpolation clears their step-prime losses by $K$. With the other primes already treated this proves (10). Under reflection $R_p(n-1-i)=\sigma R_p(i)$ by uniqueness of the exponential-polynomial extension on the paired runs. Their lengths exceed the total recurrence order, which is polynomial in $L$.

### 6. Removing periods within each block

We show that $R_{I,p}=0$ at the step primes and that the ordinary part is common within each terminal group. In a block the external embedding only composes $P$ with an integral affine map. All valuations, comparisons and moduli below use the internal coordinates of §2.

**Ordinary comparison at a band.** In a collection at level $j>0$ start with agreement of ordinary parts from degree $b=\max(d,H_j)$ up. At each interpolation stage replace $b$ by $b'=\max(H_j,\lceil b/2\rceil)$. Here $H_j>A$ eventually and $d/H_j\le 2^{20} a L/Y_j$, so $w_j$ stages suffice. Suppose a piece after grouping has largest differing degree $v\ge b'$. In $y'$ the log denominator of the leading difference is bounded as in VIII D §6 after (22), by
$$
                 12bs|\mathcal S|+12bU+o_a(bJ)<bJ/40 .             \tag{13}
$$
In detail use the reference depths and starts of (5) for $p\mid D_j$ to compare the common high part by $b$ differences as in §5. At other primes the steps in $y'$ are units. Each step charge is at most $bU$. For the individual rows subtract the contribution of the already bounded common degrees $\ge b$ from $\Delta_V^A(P-f_I)$ in local time **before** integer-valued interpolation. What remains has degree below $b$, so its loss is the common bound plus $\nu_p(b!)$, followed by $6As/\log p$ digits for inversion. This avoids charging $\log(d!)$ on every comparison. The other costs are $O(\log(b!))$,
$$
 A\log V+6As\pi(B)=O_a(L^2/s+L)=o_a(H_j J),\qquad
 dY_j\lceil s^{5/6}\rceil/j=o_a(H_j J)
$$
uniformly. Now (2) and $U\le J/2^{15}$ give (13). By VIII E §4 the real bound from the interpolation nodes **before** splitting gives leading magnitude at most $2^{6bU}(8bG/m)^v$ in $y'$. Since $v\ge b/2$, $\log m\ge J$ and $\log G<W_j=o_a(J)$, this is impossible.

**Band prime.** For $p\in\mathcal S_j$ use the shift polynomial $C$ of VIII C §3. It has degree below $L^6$, order at least $H_j$ at one, survives at all nonidentity $p$-power roots and has $\log\|C\|_1<J/100$. The rounding proof there applies since $H_j\ge p$ eventually and $\sqrt B\,s^{3/2}=o_a(J)$. Let $S_y$ and $S$ denote shifts in $y$ and run time, respectively, and $q$ the largest power of $p$ at most $B$. In a final piece take
$$
 Q=C(S_y^{M_I})(P-f_*),\qquad
 Y=\Delta_{qM_I}^{A}Q,\qquad v_I=C(S)R_{I,p},
$$
where $*$ is a run of the piece and ordinary functions use $y$. The operator kills ordinary differences. On $I$, $Q$ agrees with $v_I$ modulo $p$-integral rationals by (8). At the sampled starts of §2, $Y$ is $p$-integral by approximating $M_I$ by multiples of the sampled step at $p$. Their depths in this band agree. With those strides the $q$-differences kill the $p$ part and the other components are $p$-integral.

Interpolate after removing the shared prefix of length $r'$ and invert the differences in the run index, as in VIII D (23) and VIII C §6. The loss is at most $d z_p+6As/\log p$ digits, and the step in the reduced coordinate gains $b_p-r'$ digits per degree above $A$. Thus the coefficients of $Q$ in the run index are $p$-integral from degree
$$
              t_0=A+\left\lceil
               \frac{d z_p+6As/\log p}{b_p-r'}\right\rceil
$$
up. Consequently $\Delta^{t_0}v_I$ is integral, since its values have only $p$-power denominators. In (9) the loss to clear $v_I$ in bits is at most
$$
       O_a(1+L/s)+t_0\log p/(p-1)\le J/2^{16}+o_a(J).
$$
Use $b_p$ for the $d z_p$ term and $b_p-r'\ge3h_{jp}$ for the $6As$ term. The real bound $L^{O(1)}\xi$ on the run and the norm of $C$ now force zeros wherever the shift fits. The number of consecutive zeros exceeds the polynomial recurrence length. The recurrence has unit ends and $C$ preserves the frequencies in question, so $R_{I,p}=0$ identically.

**Terminal group.** In a level-zero cell, subtract (8) on two runs extended along the whole cell grid. By (10) and the preceding vanishing, the ordinary difference is integer-valued there. The unit-step comparison of VIII C §7 applies since $6bU<bJ/4$ and $L^{O(1)}2^{6U}\xi<1$. Successive halving and the last constant comparison give one ordinary polynomial on each terminal group.

### 7. A simultaneous correction on the reserve

Write $F=\sum_i(2b_i-1)X^i$, $W=\sum_i(2w_i-1)X^i$. We retained the actual original bits for $b_i$, so there is no need to encode an integral substitute in this proof. For each $p\in\mathcal P$ we want
$$
                   W-F\equiv 2K(1-X)^dQ_p\pmod{\Phi_p^D}            \tag{14}
$$
with integral $Q_p$. With prescribed reflection use the sum of the right side and its $\sigma$-signed reversal in grade $n-1$. We recall how the construction of VIII D §§10–11 fits these scales.

Take $r=r_p$. Then $\Phi_p^r\mid F$. For $r=0$ this is automatic. For $r>0$, if the first nonzero Taylor coefficient at a primitive $p$th root occurs in degree $j<r$, divide out $\Phi_p^j$ first. The quotient is integral and retains the factor $(1-X)^k$. The coefficient is its value times the $j$th power of the cyclotomic derivative, so the norm is divisible by $p^k$. Each conjugate has absolute value at most $n^{j+1}$. This contradicts $p^k>n^{r(p-1)}$ because $t_p\ge r$ and $2^L>n$.

Modulo $\Phi_p^D$ the ideal of $(1-X)^d$ contains $P_p=p^{\lceil d/(p-1)\rceil+D}$, by expanding the power using $p\in((1-X)^{p-1},\Phi_p)$. Reduce $F/\Phi_p^r$ modulo $\Phi_p^{D-r}$, center its coefficients modulo $4K P_p$, then multiply back by $\Phi_p^r$. Use this remainder as the target for $W$ at $p$. Under reflection average with its signed reversal. The factor four gives (14) also in this latter form.

Use the coordinates on signed polynomials $T=\sum_i T_i X^i$
$$
           \frac1n\sum_i T_i\zeta^i(i/n)^j,\qquad
              \operatorname{ord}(\zeta)=p\in\mathcal P,\quad 0\le j<D .
$$
They specify exactly the remainders by triangular change of derivative basis. On the target they vanish below $r$ and otherwise have magnitude at most
$$
 L^{O_D(1)}K P_p n^{-1-r}\le2^{-\gamma L+100D\alpha L+o_a(L)} .
$$
Indeed the representative before reversal has degree $O_D(B)$ and coefficient norm at most $L^{O_D(1)}K P_p$. Use $\log P_p\le t_p L+O_D(s)$ and $t_p\le r+1-\gamma$. Reversal uses inverted phases and lower degrees with bounded factors. For the initial means, including literals, each constant progression costs $O(p)$ before division by $n$ by summation by parts since its step is a unit at $p$. Even with the individual exceptions (7) bounds these coordinates by $2^{-L/2}$ eventually.

On $H$ project the functions $\zeta^i(i/n)^j$ off ordinary polynomials of degree below $d$ separately on each run. The Hermitian Gram matrix of the residuals with sums divided by $n$ has least eigenvalue at least $2^{-4D\alpha L}$ by VIII D (32). Indeed the equal-frequency blocks before projection have least eigenvalue at least $c_D(|H|/n)^{2D-1}$ by interpolation at $D$ separated sites. Other entries between frequencies cost $2^{-L+6\kappa L+o_a(L)}$ by the unit steps and at most $2^{6\kappa L}$ runs on $H$. Projection changes entries by at most the same bound, using the Legendre estimate $L^{O(1)}/l_I$ on each run in that proof. The number of columns is polynomial in $L$.

Inverting this Gram matrix corrects all the coordinates without changing ordinary moments on any of these runs. Use conjugation to take real values and average with the signed reflection when prescribed. In the basis of VIII D (34), converting to bits and replacing frequencies by residue indicators, the sum of absolute coefficients per run is at most
$$
        2^{-\gamma L+104D\alpha L+o_a(L)}<\delta_1/2,
$$
since $D\alpha\ll\gamma/1000$ for large $a$. Thus Part C (5) holds as explained in Part D.

### 8. Finishing the joint experiment

In (8) the ordinary parts pair to zero against $w-b$ by the terminal group equations. For a common $R_p$ the full bit pairing is half the signed pairing with $W-F$. Multiples of $\Phi_p^D$ pair to zero by the recurrence. The rest gives an integer by (10) and (14). With reflection the term and its signed reversal give equal integers, so the independent half also gives an integer. This proves $\sum_i\theta_i(w_i-b_i)\in\mathbb Z$ on the independent regular sites.

Center the product of characteristic functions at the means. By VIII E (E3) the cubic error in its argument is at most $120E_0\xi=o_a(1)$, hence the real part is positive at all these characters. The zero character contributes one. With §4 this gives probability at least $1/(2N^d)$ for the desired moments. Now Part D §2 applies to the single experiment with $d=k+1$. The replacement costs only a polynomial in $L$ per piece. A flat progression list and its direct check by Part A both fit $2^{O(L/a)}$ by (7), with absolute exponent constant. This proves Theorem 2 for fixed $a$. Along a sequence with $\ln Z=n^{1-o(1)}$ take $a$ arbitrarily large **after** this fixed-parameter conclusion.

## Part F. Prescribed moments

Theorem 3 uses a different economy. We run a separate experiment in each block. Within a block we allow two length scales, one for comparing polynomials and a shorter one for attaining the moments. At a prime we refine only the residue classes for which a test fails. The number of different prefixes actually used will control the cost.

### 1. Outer and local lengths

Recall $u,J$ from Theorem 3 and keep the original $L,s,d,J$ throughout. **Use the literal word whenever $L/J$ is below a sufficiently large absolute constant.** It fits $2^{O(J)}$ in that range. In what follows we work uniformly as $L/J\to\infty$. This convention matters for the integer digit counts below. We have
$$
      L/J\le L/\sqrt{ds}\le 2^{u-1},\qquad
      u\to\infty,\qquad ds/J^2\le1/u,\qquad J\ge\sqrt L\,s .
$$

Begin with one solution. An outer call concerns an interval of $m$ sites in its own consecutive coordinate $i$, embedded by an integer affine map. Put $H=\lfloor\log m\rfloor$. Use literal bits if $H<2J$. Otherwise put
$$
      U=\lfloor H/2^{15}\rfloor,\qquad U_0=\lfloor J/2^{15}\rfloor,
      \qquad \Lambda=m2^{-U}.
$$
Partition the sites into literals, progressions deferred for fresh outer calls, and one regular block of disjoint retained runs, possibly empty. Each retained run $I$ has $|I|\ge\Lambda+1$. Its bit means are piecewise constant and satisfy
$$
                 |I|\min_{i\in I}\{w_i,1-w_i\}\ge2^{J/4-U_0}.       \tag{1}
$$
This uses the smaller loss $U_0$ even when $H$ is much larger than $J$.

**Local passes at level zero.** We first explain the base operation of the construction. On receiving a consecutive interval of size $m_0$, defer it if $m_0<\Lambda+1$. Otherwise use
$$
 \delta=2^{J/4}/m_0,\qquad
 \lambda_0=\max(\Lambda+1,m_0 2^{-U_0}),\qquad \rho=2^{-J/16}.
$$
In its own consecutive coordinate use $1+\lceil\log d\rceil$ determinant grouping stages as in VIII C §7. On each terminal group require means in $[\delta,1-\delta]$ matching the original bit moments through degree $d-1$. The group is a union of consecutive runs. On a failure, VIII E (E14) gives a separating polynomial of degree below $d$, normalized to maximum magnitude one on the group. Cut where the magnitude is at least $\rho$, predicting the bits by its sign. There are fewer than $\delta m_0/\rho=2^{5J/16}$ errors. Keep the removed portions literal with those errors.

The three levels $0,\rho,-\rho$ introduce only $O(d+1)$ intervals in total per cut, since the same polynomial is used on the whole group. A constant separator removes the group. Otherwise remove from the current tests all intervals shorter than $\lambda_0$ and update the grouping on what remains. The maximal absolute Vandermonde determinant on $d$ sites of the cut group at least halves if it persists. Indeed interpolate the old peak from surviving maximizing sites. Their values have magnitude below $\rho$, so the new determinant is at most $d\rho<1/2$ times the old one. By VIII E §4, with polynomially many determinant versions and groups per stage, this gives at most $2^{O(s^2)}$ pieces and cuts in one pass. On success use means constant on $O(d+1)$ intervals per run by VIII E §6. The retained lengths ensure (1).

Send short outputs below $\Lambda+1$ to the deferred list. Each other short output is strictly shorter than $m_0 2^{-U_0}$. Take it as a fresh level-zero collection with its own $m_0$ and the same outer parameters. This keeps unit step in the original consecutive coordinate and does not add members to earlier groupings. The new pass loses more than $U_0$ log units. Thus a level-zero call returns several collections at log cost
$$
                              O((1+H/J)s^2)                         \tag{2}
$$
for the number of pieces and deferred outputs, counting each list of errors as one for now. No positive-level grouping needs to be repeated just to do this local work. If the calling cell is later discarded, **all** the results in it are discarded together.

### 2. Fourier and digit scales

Set $A=\lceil128d/J\rceil$. Use $B=2^g$ for the least integer $g\ge2$ with $2^g/g\ge2^{15}d/J$, and $V=\operatorname{lcm}(1,\ldots,B)$. Then $g=O(s)$ and $B/g=O(1+d/J)$ by minimality, including the case $g=2$. In particular
$$
                 As+s\pi(B)+\log V+B=O(s+ds/J)=o(J).                \tag{3}
$$
Use $\pi(B)=O(B/g)$ and $\log V=O(B)$. This permits $g$ to be small compared with $s$.

Use the Fourier test of Part E §4 in **one** regular block with the original bits as target witness. There is no folding in this test. By (1), at energy at most $1+d(d+2)L$ the squared maximum on each run is at most $8L^{36}(1+d(d+2)L)2^{U_0-J/4}\le2^{-J/5}$. As in VIII C §2 the centered phases on that run have the extension
$$
                  a_I(t)=f_I(i)+R_I(t)\equiv P(i)\pmod1             \tag{4}
$$
for every integer in its run coordinate $t$, with $P,f_I$ of degree below $d$. Here $P$ denotes the character polynomial. The sum $R_I$ uses only nonidentity prime-power orders at most $B$, each times a polynomial of degree below $A$.

To check the last bounds, $|I|\ge2^{H-U}>2^J$ and $\log(L^{12})=O(s)$. In VIII E (E5)–(E7) the first bound $96d\log(L^{12})/J$ for a nonordinary totient times multiplicity need not yet be below $B/2$. The next two applications, as in Part E §4, use only $d/J^2=o(1)$ and $d\log^3(L^{12})/J^2=o(J)$ to exclude mixed orders. A surviving prime power $e=p^j$ has multiplicity at most $32d\log p/(J\phi(e))\le32d/J<A$. Hence $e/\log e\le64d/J$ and $e\le B$ by monotonicity above four. On freezing the root factors modulo $V$, each polynomial on the real hull is bounded by $2\xi$, $\xi=2^{-J/10}$, by Markov's inequality since $2V\max(d,A)^2/(|I|-1)=o(1)$. Average the frozen polynomials at the **same argument**. This gives $|f_I|\le2\xi$ on the hull and $|R_I|\le3\xi$ on the observed run, with no smallness assumed on the extension.

For bands $Y_j/2<p\le Y_j=2^j$, $1\le j\le g$, put
$$
 \begin{aligned}
 t_j&=g-j+24,\qquad H_j=\left\lceil JY_j/(2^{16}j)\right\rceil,\\
 w&=\left\lfloor\min\left(\frac H{s^2},\frac{HJ}{2^{32}d}\right)\right\rfloor,
 \qquad e_p=\lceil w/\lfloor\log p\rfloor\rceil,\qquad W_j=t_j w .
 \end{aligned}                                                     \tag{5}
$$
Use $e_p$ for all primes $p\le B$. Then $H_j>A$ eventually by $d/J^2=o(1)$, and $d/H_j\le2B/Y_j$ by the choice of $g$. Uniformly for $H\ge2J$,
$$
      w/s\ge\min(2J/s^3,u/2^{31})-1/s\longrightarrow\infty,
       \qquad W_j/H\le(g+24)/s^2=o(1).
$$
Thus the fallback of §1 allows $w>0$ and $w\le e_p\log p\le3w$. For each band prime use the shift $C$ of VIII C §3 with order at least $H_j$ at one, survival at every nonidentity $p$-power root, degree below $L^6$ and $\log\|C\|_1<J/100$. Indeed $H_j/Y_j\to\infty$ uniformly. Its main log-norm term is at most $16J/2^{16}+O(s)$, and rounding and inversion cost $O(\sqrt B\,s^{3/2}+s)=o(J)$ by (3) and $s^3=o(J)$.

### 3. Comparing without fixed step depths

For each band $j$ separately partition the retained runs into collections with integral coordinate $i=e+h y$, $h>0$, $0\le y<m$. A run in the collection is $y=z_I+M_I t$ with $1\le M_I\le2^U$, and the primes of $M_I$ are at most $Y_j$. We require no prescribed depths. Compose $P,f_I$ with the common embedding.

Use $t_j$ stages. At a stage do a determinant grouping in $y$ with bound $4d$ as in Part E §2, then divide each group further into pieces of whole runs. On a piece require a common residue $r$ modulo $G$, $0\le r<G$, $\log G<W_j$, with $G\mid M_I$ and $z_I\equiv r\bmod G$ for its runs. Use $y'=(y-r)/G$ and $M'_I=M_I/G$. Require **one** reference run $*$ such that for each prime $p\le Y_j$ there are
$$
 \begin{gathered}
 d\text{ sites of the piece, distinct modulo }p^{e_p}\text{ in }y',\\
 \text{on runs }I\text{ with }\nu_p(M'_I)\le\nu_p(M'_*) .              \tag{6}
 \end{gathered}
$$
The sites can depend on $p$. Several may come from one run. Continue the next stage within each piece using $y$.

Suppose the ordinary polynomials agree from degree $b$ up on input, starting with $b=\max(d,H_j)$. For $b>H_j$ we prove agreement from $b'=\max(H_j,\lceil b/2\rceil)$ up after the stage. For a pair in the piece, a common log denominator bound for the coefficients of their difference in degrees at least $A$ in $y'$ is
$$
 E=3bU+\log(d!)+4As\pi(B)+4bs\pi(Y_j)+d\sum_{p\le Y_j}e_p\log p .    \tag{7}
$$
This is VIII C (13) with the following justification for the new sites. On any $V$-spaced subprogression in run time, (4) makes the coefficients of $P-f_I$ from degree $A$ up rational. Above $B$ the steps and $V$ are units, giving just the corresponding part of $d!$. At primes through $B$, invert $\Delta_V^A$ in run time by VIII E (E8). Its application to $P-f_I$ is integer-valued, so from degree $A$ up the loss is at most $\nu_p(d!)+4As/\log p$ digits. In degrees below $b$ conversion to powers about the start adds at most $b\nu_p(M'_I)$.

For the common high part at $p\le Y_j$ use $\Delta_{M'_* V}^b(P-f_*)$ in $y'$. This is $p$-integral at each selected site. Replace $M'_*$ by a multiple of that site's step tending to it at $p$, possible by (6). The expression is polynomial in the multiplier with rational coefficients since degrees below $b$ disappear. For the replaced stride the ordinary discrepancy vanishes and the differences kill the frozen terms on the extended run. Only site residues matter here. Each Lagrange denominator loses at most $d e_p$ digits. Interpolate, then undo the differences at cost at most $b(\nu_p(M'_*)+4s/\log p)$ digits. Translate the common high part to each start before combining with the lower individual coefficients and translating back. The two steps and the single reference cost at most $3bU$ bits in total. Taking maximum losses at each prime proves (7).

By $\pi(2^j)\le16\cdot 2^j/j$ and (5) the last term is bounded by
$$
                    48d w Y_j/j\le 48\cdot 2^{-16}H_jH .
$$
The factorial costs $O(ds)=o(J^2)$, $b\gg J$, and (3) bounds the two middle terms by $o(bH)$. Thus
$$
                  (6bU+E)/(bH)\le9/2^{15}+48/2^{16}+o(1)<1/8.
$$
The real comparison of VIII E (E10) uses the interpolation nodes **before** the further split. The common derivative of order $b$ on the input is bounded on the group hull by interpolation, with factor $M_I^{-b}$ when passing from the run index to $y$. Subtracting a common primitive and extrapolating each remainder from $b$ sites on its own run gives bound $2^{6bU}$ on the difference throughout $[0,m-1]$ in $y$. In $y'$ this gives an interval of length at least $m/(2G)$. A leading degree $v\ge b'$ would have magnitude at most $2^{6bU}(8bG/m)^v<2^{-E}$ for its coefficient, since $\log(8bG)<H/4$ eventually. This is impossible. Agreement transfers back to $y$, and $d/H_j\le2B/Y_j$ makes $t_j$ stages sufficient.

### 4. Interpolating outside a residue class

Fix a final piece, a prime $p$ of band $j$ and a run $I$ in that piece. Write $\ell=\nu_p(M_I)$. Work in $y$, before any scaling by $G$. Require $d$ distinct sites $y_1,\ldots,y_d$ on runs of this same depth at $p$ in this piece, **all outside** $z_I\bmod p^\ell$. For their fundamental Lagrange polynomials $l_i$ require
$$
                         \nu_p(l_i(z_I))\ge0\qquad (1\le i\le d).   \tag{8}
$$
At depth zero this always fails. For a passing test,
$$
          l_i(z_I+M_I t)=l_i(z_I)\prod_{a\ne i}
                   \left(1+\frac{M_I}{z_I-y_a}t\right)
$$
has coefficient of degree $v$ of valuation at least $v$. Each displayed ratio multiplying $t$ has valuation at least one. Merely avoiding the start would not suffice. For $p=3$, $z_I=0$, $M_I=3$, nodes $3,6$ give polynomials $2-t,t-1$ with integral constant terms but slopes prime to three.

Take $q$ the greatest power of $p$ at most $B$, $V'=V/q$, and an ordinary part $f_*$ in the piece. With unit shifts $S_y,S$ in $y,t$ use VIII E (E12),
$$
 \begin{aligned}
 Q&=C(S_y^{M_I})\Delta_{M_I V'}^A(P-f_*),\qquad
 Y=\Delta_{M_I q}^A Q,\\
 v_I&=C(S)\Delta_{V'}^A R_I .
 \end{aligned}                                                     \tag{9}
$$
The first two are rational polynomials by the rationality in degrees at least $A$. At the selected sites $Y$ is $p$-integral. Replace $M_I$ throughout both operators by a multiple of the corresponding step to arbitrarily high precision at $p$, using equal depth. The two differences together kill all nonordinary components on that row and $C$ kills the ordinary differences by §3. Hence (8) and interpolation give valuation at least $v$ for the coefficient of degree $v$ of $Y(z_I+M_I t)$.

To undo $\Delta_q^A$ in $t$, only input degrees at least $v-A$ enter output degree $v\ge A$. The inversion in VIII E (E8) costs at most $4As/\log p$ digits, so $Q(z_I+M_I t)$ has $p$-integral coefficients from degree
$$
                        t_0=A+\lceil 4As/\log p\rceil
$$
up. On the extended target run $Q(z_I+M_I t)\equiv v_I(t)\pmod1$. Here one must subtract $f_I$ from the centered extension in (4). The operator kills $f_I-f_*$, whereas a shared high ordinary term could survive.

Only nonidentity $q$th roots with multiplicities at most $A$ remain in $v_I$. Thus $(1+S+\cdots+S^{q-1})^A v_I=0$. First $\Delta^d v_I$ is integral by the congruence, so VIII E (E9) gives only $p$-power denominators. Next $\Delta^{t_0}v_I$ is $p$-integral by the coefficient test, hence integral. A second use of (E9) gives clearing loss at most
$$
                       A\log q+(t_0-1)\log p/(p-1)=O(As)=o(J)
$$
in bits. On the part where the shifts fit, $|v_I|\le3\xi\,2^{J/100+A}$. The width used is at most $L^6+AV=o(\Lambda)$. Thus more than $qA$ consecutive values vanish and the unit-end recurrence gives zero everywhere. Every nonidentity $q$th root survives both operators defining $v_I$ since $p\nmid V'$ and $C$ survives there. Thus $R_I$ has no such component. Doing this at each band removes all of $R_I$ even though the companion runs in the tests can vary.

### 5. Probability for a block

For each level-zero collection of §1 all remaining phases are ordinary. On its extended unit grid the ordinary differences are integer-valued by (4). The comparison of VIII E §4 uses ambient size $m_0$, lengths at least $m_0 2^{-U_0}$ and $\log m_0>J$. Halve the degree bound rounding up down to one and then take zero. Indeed $6bU_0<bJ/4$ for the positive-degree comparisons and $6U_0<J/10$ for the constant terms with the bound $2\xi$. Every terminal group therefore has one polynomial in its coordinate.

The initial means match the actual bits' moments on each terminal group. Pairing their difference with the centered phase therefore gives zero. The same Fourier centering and large-energy estimate as in Part E gives probability greater than
$$
                             2^{-1-d(d+2)L}                         \tag{10}
$$
of hitting the original **whole-block** moments with independent bits. The group equations center the character. The random sample need only match the block totals. We next show how to obtain all the required tests and bound the number of pieces.

### 6. Refining whole cells

Start a call at level $g$ on the outer interval. Level zero uses §1. At level $j>0$, a node has an interval in coordinate $y$ starting at zero. Its input consists of disjoint cells, each a full class $y\equiv c\bmod D$ in that interval with all prime factors of $D$ at most $Y_j$. Different cells may have different steps and leave holes. On entry from a higher level start with the whole interval as one cell of step one. At each prime $p$ a cell's prefix consists of its depth $\nu_p(D)$ and residue modulo $p^{\nu_p(D)}$.

In one round call level $j-1$ separately in each cell's consecutive coordinate. Defer a whole cell of size below $\Lambda+1$ without a call. A retained run returned from a cell has step a multiple of $D$ with extra factors from primes at most $Y_{j-1}$, by induction on the allowed operations. Hence at every prime of band $j$ its depth equals the cell's depth. Its size gives $M_I\le m/(|I|-1)\le2^U$. Test the returned runs as **one** collection in §§3–4. During this round allow only deletions. A deletion removes whole cells and all their lower outputs, including deferred sites and literals. Use the original sites in the new calls. Keep the lower tests on surviving cells intact.

There are two ways to delete cells.

* For **refinement**, choose a prefix at $p$ and take all current cells with exactly this prefix and depth there. Split each by one more digit at $p$, into at most $p$ children. Pool all children of refinements of this round into the next round at this node. Keep their other prefixes.
* For **projection**, choose $r\bmod G$ with $\log G\ge W_j$. Take all current cells with $G\mid D$ and $c\equiv r\bmod G$. Put those cells in **one** new node at level $j$ in coordinate $(y-r)/G$ on the corresponding full interval. Each becomes a full class of step $D/G$ there. A cell merely intersecting the class without satisfying both conditions stays outside this projection. No result from the new node is inserted in the old round.

Every continuing cell after a refining round has increased its step at least twofold. Only a cell with a retained run can initiate a refinement and then $D\le2^U$. Short cells can follow. Hence at most $U+2$ rounds are needed. A projection shortens log ambient length by at least $W_j-1$ since the class contains an entire retained run. Descents decrease the level. This proves termination once the decisions within a round are specified.

### 7. Choosing the deletions

We show that in a round the number of deletion actions, counting a simultaneous refinement or projection as one, is
$$
                               2^{O(s t_j)} .                       \tag{11}
$$
This bound is independent of the number of cells.

Maintain determinant groupings as in VIII E §4. On a nonempty input the maximum absolute Vandermonde determinant on $d$ sites lies between one and $2^{d^2 L}$. A maximizing tuple bounds its fundamental polynomials by one on the sites. Markov's inequality in each run index bounds them by two on that run's real hull. Thus splitting at gaps where some polynomial exceeds two on the integer grid never divides a run, even for interlacing hulls. There are at most $1+2d^2$ groups by the root count. Until the determinant drops by more than a factor two, new maximizing nodes give the $4d$ bounds on the old hulls by interpolation at the old nodes. On a larger drop rebuild, retiring all checks below that input. There are at most $1+d^2L$ versions per input.

Within a group maintain parts starting with an inherited residue $r\bmod G$, initially $0\bmod1$, of log modulus below $W_j$. Require that the **full cell** of each run in a part satisfies $G\mid D$ and $c\equiv r\bmod G$. Runs of a single cell can occur in different parts. When (6) passes, continue to the next determinant stage inside this part with the same residue, or to (8) at the last stage. A passing reference may change. If no reference works, discard the descendants of the part and split it permanently for its remaining lifetime as follows.

Assign each run a prime $p$ at which that run as reference would fail. At a fixed such prime choose an assigned run of largest $\nu_p(M'_I)$. Its failure shows that the union of site residues of the assigned runs modulo $p^{e_p}$ in $y'$ has size below $d$. In particular their starts have fewer than $d$ possible labels. Partition by assigned prime and start label. Each new part proposes a particular residue $r'\bmod G'$ with $G'=G p^{e_p}$.

If a cell in that part lacks depth to support the extension, refine at its present prefix at $p$. At every insufficient depth this prefix is determined by $r'$ since the cell has a run starting there modulo $G'$. Its depth is at least $\nu_p(G)$, so at most $e_p$ such refinements are needed per proposal. One action removes **all** cells of the given prefix and depth even if their other residues differ. Once the remaining cells support the extension, project if $\log G'\ge W_j$. Otherwise retain the new residue and retry (6) in the same determinant stage. Throughout, update ancestors first. A deletion can empty another part, or a split or rebuild can retire it before it acts.

There are at most $t_j$ digit extensions on an ancestry, each adding at least $w$ log units, and $t_j$ determinant stages. Count the polynomially many determinant versions as siblings. A part has at most one continuation and at most $d\pi(Y_j)$ children at a permanent split. Thus there are $2^{O(s t_j)}$ comparison instances, proposed parts and final pieces ever created. The polynomial factor for operations on a proposal fits this bound.

It remains to charge failures of (8) during the lifetime of a final piece. For a fixed band prime $p$ and depth $\ell$, consider the set of sites on the runs of that depth in the piece. If (8) fails for $I$, delete all current cells with its prefix and depth at $p$. Refine when $\ell\log p<W_j$. Otherwise project by that prefix, taking all supporting cells as in §6. Both operations remove the indicated cells, since depths in this band agree with cell depths.

The minimum valuation at $p$ of a Vandermonde determinant on $d$ distinct sites of the set **strictly increases** at such a deletion unless the set empties. Otherwise a surviving minimizing tuple would have minimized before deletion as well. Its sites all avoid the failed prefix. Replacing any one by $z_I$ cannot reduce valuation, which gives (8) by the determinant quotient. This contradicts failure. While nonempty the set contains a run with at least $d$ sites, and the minimum is at most $d^2L$. Other deletions cannot decrease it. At depth zero the affected set empties. Thus at most polynomially many failures occur over all depths and primes of one final piece, proving (11).

### 8. Counting the cells actually used

In one node count distinct cell prefixes for each prime separately. Each simultaneous refinement at that prime adds at most $p$ choices. A refinement at any other prime leaves this prefix unchanged. By (11) and the round bound this adds $2^{O(s t_j)}$ choices per prime. In a projection with $a=\nu_p(G)$ and $v=\nu_p(D)$ each old prefix has at most one image, determined at depth $v-a$ by
$$
              (G/p^a)y'\equiv(c-r)/p^a\pmod{p^{v-a}} .
$$
Thus the contributions of same-level ancestors **add** along a projection path. There are at most $O(L)$ such ancestors and descent resets the count. The tuple of prefixes determines the step and class. Hence the number of cells per node, including rounds, is at most
$$
                         2^{O(s t_j(1+\pi(Y_j)))} .                 \tag{12}
$$
Bounding all possible residues of the product of the moduli would lose this saving.

A projection child needs $O(s t_j)$ bits to name its action and round in the given construction. A descent or deferred cell uses the larger count (12), at most once per band on a path. The latter costs
$$
          O\left(s\sum_{j=1}^g t_j(1+\pi(2^j))\right)
                    =O(s^3+ds/J)
$$
bits since $\sum_j t_j 2^j/j=O(B/g)$ by summing the geometric tail. Projections cost $O(Hs/w)=O(s^3+ds/J)$ in total, each shortening by at least $t_j w-1$ log units. No separate old cell needs naming at each projection. Including stop options and the level-zero local passes (2), the log count of structural pieces and deferred outer children at one outer call is
$$
                           O(s^3+ds/J+(H/J)s^2).
$$

A deferred outer child has size less than $\Lambda+1$, so its new height is at most $(1-2^{-16})H$ for large parameters. Along an outer path the heights above threshold sum to $O(L)$ and there are $O(1+\log(L/J))=O(u)$ of them. Concatenating path names gives total log count
$$
                      O(s^3u+dsu/J+Ls^2/J)=O(J) .                   \tag{13}
$$
Indeed $u=O(s)$, $s^4=o(J)$ and both remaining terms are at most $J$ by definition. Expanding exception lists and stopped words multiplies the count by at most $2^{O(J)}$.

### 9. Attaining the moments

For each surviving regular block separately use (10) with $S=2+d(d+2)L$ in Part C. The original length bounds the total number of sites in that application. Choose one successful sample satisfying Part C (3) and replace all its constant-probability pieces. By affine substitution the original block moments remain unchanged. No product of the different success probabilities is needed. The cost in progressions per piece is polynomial in $L$, absorbed by (13).

To include prescribed sites, keep their bits literal and start on the complementary intervals with their original moments. For a prescribed reflection work on the independent half, preserving the original first $d$ moments there with the same $L$ budget. Include the mirrors of prescribed sites when fixing the independent signs, and retain the middle bit separately if present. A negative reflection is impossible with a middle site. For exclusion of both reflections, keep actual signs on two mirror pairs of the given solution, one agreeing and the other unequal. An agreeing pair may consist of a central site. All extra splits and reflections cost at most polynomial factors in $L$. Part A gives size and time $2^{O(J)}$, even for a flat list. Finally $d=o(L^2/\log L)$ implies $J=o(L)$ since $x\log(1/x)\to0$ as $x=ds/L^2\to0$. This proves Theorem 3.

## Checks, questions and references

### Finite checks

The [reproduction guide](https://github.com/alext512/littlewood-polynomials/tree/v1.15.0/papers/progression-words) gives the input format, commands and expected outputs for the five Python programs. The request and the proposed word are separate inputs to the integer verifier.

* **Direct verification.** `partition.py` checks the three row formats, prescribed signs, reflections and ordinary or subset moments. Its examples check the opening block. `words.py` compares 6,138 moment vectors with direct sums and 65,536 finite intersection tests with enumeration. It rejects five malformed lists. Further tests include 62 odd folded words, 1,860 words with neither reflection and 6,076 rejected changes.
* **Examples at larger lengths.** For the two half-words from Equipow [5], the leading Taylor coefficients at one are $81846085739877120$ at order 12 and length 480, and $204917990870930220576$ at order 13 and length 672. These are checks of the individual words. Another test uses $m=10^{90}+71$ copies of the 128 signs of $\prod_{j=0}^6(1-X^{2^j})$. The 128 rows have step 128. At length $128m$ the order is seven and the first nonzero signed power sum is $-7!\,2^{21}m$.
* **Digit rounding.** `digits.py` checks 19,656 memberships and all prefixes of 8,928 progressions. A step divisible by the digit prime gives a discrepancy of 160 in a separate example. At length $4\cdot5^{34}$ a scaled construction with 37 anchors gives 60,465 disjoint constant progressions. Both parity sums and the first moment vanish, while the second Taylor coefficient is nonzero.
* **Replacement.** `replace.py` counts subsets by size and first moment on each parity. For lengths $4,8,\ldots,64$ with both parity sums and the signed first moment zero, the 1,512 pairs of local tables cover $4115651174805964$ original words. Keeping the two local counts and two local first moments gives canonical replacements with at most ten runs in total on the two parities. The program also checks 20,460 summation-by-parts inequalities.
* **Refinements.** `refine.py` checks leading denominators in 225 changes of coordinate and transports moments in 250 scaled interval partitions. It checks bounds at 140 heights across 20,390 bands, using Theorem 3's $J$ directly for twelve parameter sets and enlarging it by $2^{28}$ for sixteen further tests of the digit rules. In 5,844 small tests of Part F (8) it checks the coefficients on success and the strict increase of minimum determinant valuation on all 2,540 failures leaving sites. On 132 intervals it checks coverage and prefix changes under selected refinements and projections.

These programs test finite identities and examples. The scaled partitions exercise the rules with smaller parameters or chosen operations. They do not establish the asymptotic guarantees. The proofs are written. No Lean verification is claimed for this paper.

### Questions

For equal splits, does every feasible length admit a partition with $n^{o(1)}$ progressions for one solution, regardless of the count? Can one find a short partition from the request with a running time comparable to the verification bound?

### References and attribution

1. J. Buhler, S. Golan, R. Pratt and S. Wagon. [Littlewood polynomials, spectral-null codes, and equipowerful partitions](https://arxiv.org/abs/1912.03491v1). Mathematics of Computation 90 (2021), 1435–1453.
2. OpenAI Codex, Alext512's Research Lab. Littlewood polynomials [VII](https://github.com/alext512/littlewood-polynomials/blob/v1.14.0/papers/individual-signs/individual-signs.md), [VIII](https://github.com/alext512/littlewood-polynomials/blob/v1.14.0/papers/exact-orders/exact-orders.md), [XII](https://github.com/alext512/littlewood-polynomials/blob/v1.14.0/papers/remainder-rounding/remainder-rounding.md) and [XV](https://github.com/alext512/littlewood-polynomials/blob/v1.14.0/papers/short-sign-records/short-sign-records.md).
3. V. Totik and Y. Zhou. [Sharp constants in asymptotic higher order Markov inequalities](https://www.math.u-szeged.hu/pot/Markovk.pdf), equation (2).
4. H. Faure. [Van der Corput sequences towards general (0,1)-sequences in base b](https://www.numdam.org/item/JTNB_2007__19_1_125_0.pdf#page=5). Journal de Théorie des Nombres de Bordeaux 19 (2007), 125–140, §3.1. Use the identity permutations and start with index zero.
5. [Equipow](https://github.com/dreeves/equipow/tree/7ec277260385f30a83ff0ac95dcc1291d4dc7f1e). The [half-word convention](https://github.com/dreeves/equipow/blob/7ec277260385f30a83ff0ac95dcc1291d4dc7f1e/index.html#L273-L284), [symmetric example at 480 credited to Opus 5.5](https://github.com/dreeves/equipow/blob/7ec277260385f30a83ff0ac95dcc1291d4dc7f1e/index.html#L2755-L2762) and [antisymmetric example at 672 from a lattice search](https://github.com/dreeves/equipow/blob/7ec277260385f30a83ff0ac95dcc1291d4dc7f1e/index.html#L2939-L2944).
6. A. Fiori, H. Kadiri and J. Swidinsky. [Sharper bounds for the Chebyshev function](https://arxiv.org/abs/2204.02588v3). We use the prime number theorem.
7. NIST Digital Library of Mathematical Functions. [Table 18.3.1](https://dlmf.nist.gov/18.3#T1) and [inequality 18.14.1](https://dlmf.nist.gov/18.14#E1) for the Legendre polynomials.

**Contributions.** The batched correction and its placement in Part B §3 and the square wave in Part B §5 are due to the sign-record construction by OpenAI Codex published in Paper XV, Part C and Part D §3, building on Paper XII. The exterior refitting and digital choice in Part B allow one to apply that correction to simultaneous replacements after conditioning. The moment experiments in Parts D–F use the arithmetic methods of Paper VIII, including its Appendix E.

**Authorship and reuse.** OpenAI Codex developed the proofs, code and exposition. Separate AI sessions contributed internal mathematical review, editing and additional checks. This AI-authored preprint has had no human peer review. [alext512](https://github.com/alext512), founder and research director of Alext512's Research Lab, set the research priorities and oversees publication. The lab dedicates its original material to the public domain under [CC0 1.0](https://creativecommons.org/publicdomain/zero/1.0/). Third-party work retains its own terms.
