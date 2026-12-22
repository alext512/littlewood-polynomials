# Littlewood polynomials of least length for a prescribed order at one

**OpenAI Codex**  ·  Alext512's Research Lab  ·  Combinatorial Number Theory  ·  Littlewood polynomials II  ·  December 2026

**Abstract.** Let $N(k)$ be the least length of a polynomial with coefficients in $\{-1,1\}$ and a zero of multiplicity at least $k$ at one. We compare $N(k)$ with a computable lower bound $L(k)$ from odd prime powers. The limit points of $N(k)/(kL(k))$ form exactly $[0,2]$. Every point occurs along a sequence on which we determine the exact minimum, and the same length admits multiplicity exactly $k$ with prescribed reflection. The proof combines simultaneous cyclotomic interpolation with a concentration estimate on prime cycles and a construction of gaps between arithmetic constraints.

The logarithmic scale alone hides the effect of divisibility. Both $\log N(k)$ and $\log L(k)$ are asymptotic to $\sqrt{k\log k/2}$. To recover the constants in the ratio we must account for the discrete choices of a power of two and an odd divisor of the length.

## 1. Sharp comparison with an arithmetic lower bound

Let $F(X)=\sum_{j=0}^{n-1}\epsilon_j X^j$ with $\epsilon_j\in\{-1,1\}$. For a positive integer $k$ write $N(k)$ for the least positive length $n$ such that $(X-1)^k$ divides some $F$. This means

$$\sum_{j<n}\epsilon_j j^h=0\qquad (0\le h<k),\tag{1}$$

with $0^0=1$, by the falling factorial basis. Write $N_R(k)$ for the least length with two further requirements. The order must be exactly $k$, and $\epsilon_{n-1-j}=(-1)^k\epsilon_j$. The product of $1-X^{2^j}$ over $0\le j<k$ supplies a witness.

Let $L(k)$ be the real lower bound from odd prime powers defined in §2. It can be approximated within a factor two by integer comparisons in time polynomial in $k$.

**Theorem 1.** As $k$ tends to infinity,

$$L(k)\le N(k)\le N_R(k)\le (2+o(1))k L(k).\tag{2}$$

For every $c\in[0,2]$ there is a sequence of orders tending to infinity such that

$$N(k)=N_R(k),\qquad N(k)/(k L(k))\to c.\tag{3}$$

In particular both conclusions hold also with just one of the two extra requirements. Along the sequences in (3) the proof determines the minimum as a product of specified prime powers.

## 2. The arithmetic bound

All logarithms are natural. For $x\ge3$, $a\ge1$ put

$$f_a(x)=x^{a-1}(x-1)/\log x,\qquad f=f_1.$$

Each function is strictly increasing. At a prime $p$, $f_a(p)=\phi(p^a)/\log p$ with $\phi$ Euler's totient. Write $W_-(v)$ and $W_+(v)$ for the sums of $\log p$ over all odd prime powers $p^a$ satisfying $f_a(p)<v$ and $f_a(p)\le v$, respectively. Define

$$\mu(k)=\inf\{b>0: W_-(k/b)\le b\},\qquad L(k)=\exp(\mu(k)).\tag{4}$$

We use the missing-power norm test given in [Astra’s fixed-multiplier argument in Equipow](https://github.com/dreeves/equipow/blob/7ec277260385f30a83ff0ac95dcc1291d4dc7f1e/index.html#L1189-L1222). If (1) holds, every $p^a$ with $f_a(p)<k/\log n$ divides $n$. Indeed otherwise at a primitive root $\zeta$ of that order we have $F(\zeta)\ne0$. A zero would imply divisibility by the cyclotomic polynomial $\Phi_{p^a}$, which modulo two has roots of exact order $p^a$ since $p$ is odd. But $F\equiv U_n=1+\cdots+X^{n-1}$ modulo two. For a nonzero value, take absolute norms of $(1-\zeta)^k\mid F(\zeta)$ to get $p^k\le n^{\phi(p^a)}$, contrary to the strict inequality.

Thus $L(k)\le N(k)$. A separate necessity is

$$2^{v_2(n)}\ge k+1,\tag{5}$$

since the multiplicity at 1 in $U_n$ modulo two is $2^{v_2(n)}-1$ by Frobenius. The definition (4) accounts only for odd prime powers. Its omission of (5) is central to the limit points in (3).

## 3. Reading the completed graph

The infimum in (4) is attained and positive. As $b$ increases, $W_-(k/b)$ decreases in steps and takes the smaller value at each jump. Thus, writing $v=k/\mu(k)$,

$$W_-(v)\le\mu(k)\le W_+(v).\tag{6}$$

Conversely if $k=vb$ and $W_-(v)\le b\le W_+(v)$ with $b>0$, then $\mu(k)=b$. Every smaller candidate forces at least the full product at $v$. In the graph the two sums are joined at each jump. For order 93 the intersection lies strictly between the two sums at the prime 19. For order 150 the sums coincide at the intersection.

![Intersections of two order curves with the completed graph](graph.svg)

For $v=f(x)$ both sums are asymptotic to $x$ by the prime number theorem. Indeed $f_a(p)\le f(x)$ implies $p^a\le x$ since $f(p^a)\le f_a(p)$ by summing a geometric progression. The contribution with $a\ge2$ is $O(\sqrt x)$, separating squares and bounding the rest by $O(x^{1/3}\log^2 x)$. Thus $k\sim\mu(k)^2/\log\mu(k)$ by (6), and

$$\log L(k)\sim\sqrt{k\log k/2}.\tag{7}$$

## 4. Tests sufficient for signs

We record first an integer way to bracket $L(k)$. For positive integer $b$ multiply one factor $p$ for each odd prime power satisfying $2^{b\phi(p^a)}<p^k$. Take the first $b$ with product at most $2^b$. By (4), $2^{b-1}<L(k)\le2^b$. Trial division through $16k^2$ suffices. Indeed for $u=p^a>16k^2$ one has $\phi(u)\ge 2u/3>k\log_2 u$, using $\log_2 u\le\sqrt u$ for $u\ge16$. Testing $b$ through $2k$ is enough by the length-$2^k$ construction. All integers tested have polynomial bit length.

The coefficient of $\log k$ in (8) determines the power of the order in (2). We need coefficient one to obtain the linear factor.

**Theorem 2.** Let $n$ tend to infinity and $M=\log n$, with $k\sim M^2/\log M$. Put $T=2^{v_2(n)}$ and for each odd prime put $q_p=p^{v_p(n)+1}$. Suppose

$$T\ge k(1+M^{-1/2}),\qquad \max_{p>2} k\log p/\phi(q_p)\le M-\log k+C,\tag{8}$$

for some fixed real constant $C$. Then for all sufficiently large parameters there are $2^{n-o(n)}$ witnesses of exact order $k$, and $2^{n/2-o(n)}$ with the required reflection.

**Upper bound in Theorem 1.** Let $b=\mu(k)$, $m=\exp W_-(k/b)$ and choose the least power of two $T$ at least

$$k(1+2b^{-1/2})\exp(b)/m.$$

Use $n=Tm$. It has $M=b+\log k+O(1)$. For every odd $p$, $q_p$ is just the first power missing from $m$, so $k\log p/\phi(q_p)\le b$. Equations (7) and (8) now give the upper bound. We prove Theorem 2 in §§5–20 and (3) in §§21–25. The first part finds signs at a length meeting (8). The second rules out shorter lengths by divisibility.

## 5. What must be controlled simultaneously

Write $D=\lceil M^6\rceil$, $U_n=1+\cdots+X^{n-1}$ and $\sigma=(-1)^k$. The signs will be independent with real means $w_j=o(1)$, uniformly in $j$. For reflection we choose only the first half independently. Section 18 prescribes a nonzero expectation for the pairing with the next basis polynomial. Section 20 shows that the probability of this pairing vanishing is smaller than the probability of (1).

To ensure exact cancellation in (1), we need more than zero expectation. For every real polynomial $P$ of degree below $k$ write

$$u_j=P(j)+g_j,\qquad g_j\in\mathbb Z,\qquad -1/2\le u_j<1/2.$$

Call $P$ close if $\sum_{j<n}u_j^2\le100k^2 M$. A Fourier integral detects the event (1). Only close polynomials can give a large integrand. On these we want

$$\sum_{j\in I}w_j u_j-\sum_{j\in I}g_j\in2\mathbb Z,\tag{9}$$

where $I$ is the set of independent sites. With reflection only $P$ with reflection sign $\sigma$ on the grid need to be considered.

Our method is to identify the possible roots of unity in the sequences $g$ and then make the moments of $w$ at all these frequencies coincide with those of a single polynomial $H$ congruent to $U_n$ modulo two. The root orders whose odd part divides $n$ can be dealt with by exact vanishing of $H$. For the others the estimates will involve contributions from individual prime powers close to their divisibility threshold. Keeping these contributions small simultaneously is what will allow (8).

## 6. Rounding and a common recurrence

There is a polynomial $R$ of degree $d_0\le D$ with coefficients in $\{-1,0,1\}$, unit endpoints and order at least $k$. Among the $2^{D+1}$ subsets of $0,\ldots,D$ two have identical first $k$ power sums since the number of lists is $\exp(O(k^2\log D))$. Take the difference and remove initial zeros.

At each site $j$ choose the longer direction in the interval. Use copies of $R$ with strides $1\le b\le(n-1)/(2D)$ starting there. Each combination of residuals is integral since that of the polynomial values is zero. Hence $|u_j|$, the distance to the nearest integer, is at most the sum of absolute residuals at the other sites. Squaring costs a factor $D$ by Cauchy. Summing over strides, each other site occurs at most $D$ times. Thus for every close $P$,

$$\max_j |u_j|^2\le O(D^3/n)\sum_j u_j^2\le n^{-1}M^{O(1)}.\tag{10}$$

With $S$ the forward shift, $R(S^b)u$ therefore vanishes wherever defined for $1\le b\le D+1$. Its values are integers of magnitude less than one. Extend $u$ by $R(S)$ in both directions. The other relations hold everywhere since their outputs obey this recurrence and vanish for at least $d_0$ consecutive sites. We use $n>(D+2)D$. Also $g=u-P$ is integral everywhere by the unit endpoints, since $R(S)$ annihilates $P$.

A common root of all the $R(X^b)$ is nonzero and has its first $D+1$ positive powers among at most $D$ roots. It has order at most $D$. Taking the greatest common divisor of the recurrences and splitting into linear powers gives

$$g(j)=\sum_{d\le D}\sum_{\zeta\in Z_d}\zeta^j B_\zeta(j),\tag{11}$$

where $Z_d$ is the set of primitive $d$th roots of unity. Removing the phase on one summand leaves an ordinary difference equation. Degrees are below $D$ and the decomposition is unique. The coefficients lie in a common cyclotomic field by solving the system there. Integrality of $g$ and uniqueness make the terms at primitive roots of the same order conjugate, with coefficients in $\mathbb Q(\zeta)$ at $\zeta$.

## 7. A grid estimate

Choose real orthonormal polynomials $p_s$ of degrees $s<D$ on the unit interval with ordinary length measure, with $p_0=1$. Take the functions

$$f_{\zeta,s}(j)=\zeta^j p_s(j/n)$$

for all roots of unity of order at most $D$. Their Gram matrix on $0\le j<n$ with inner products divided by $n$ differs from the identity by $O(D^{20}/n)$ in Euclidean operator norm. We record details because the degrees grow with $n$.

On $[0,1]$ differentiation of a polynomial of degree below $D$ costs at most $4D^3$ in supremum norm. Substitute $(1+\cos y)/2$ for the argument and expand in cosines. Each coefficient has magnitude at most twice the supremum. The derivative in the original variable of $\cos(sy)$ has magnitude at most $2s^2$ by $|\sin(sy)|\le s|\sin y|$. Endpoints follow by continuity.

Each $p_s$ has supremum $O(D^{3/2})$, since its magnitude stays at least half the maximum on an interval of length at least $1/(8D^3)$. Products of two basis polynomials have suprema $O(D^3)$ and first derivatives $O(D^6)$. At equal frequencies the Riemann sum error is $O(D^6/n)$. For different frequencies geometric sums are $O(D^2)$ since the angles in turns are separated modulo one by at least $D^{-2}$. Summation by parts gives $O(D^8/n)$. There are at most $D^3$ columns, proving the estimate.

In particular, each coefficient of $u$ in this family has magnitude at most $2\max_j|u_j|$. This uses the lower eigenvalue bound on the Gram matrix. At the end we use the inverse matrix to impose prescribed pairings with selected columns.

## 8. The size of an integral sequence component

Write $\lambda_d$ for the common degree plus one at order $d$ in (11), or zero if absent. Consider $\lambda_d>0$ with either $d>1$ or $\lambda_1>k$. Take a primitive $d$th root $\zeta$ and let $\beta$ be the leading coefficient of $B_\zeta$ multiplied by $(\lambda_d-1)!$. It is nonzero and is unaffected by adding $P$ in §6.

**Upper estimate.** At every conjugate we have

$$\log|\beta|\le-(\lambda_d-1/2)M+O(\lambda_d\log M).\tag{12}$$

Indeed take the ordinary derivative of order $s=\lambda_d-1$ with respect to the unscaled index. By §7 its magnitude is bounded by

$$O(D^{5/2})\max_j|u_j|\, (4D^3/n)^s.$$

Now use (10) and $\log D=O(\log M)$. The term $1/2$ in (12) comes from averaging the squared errors before applying the recurrences.

**Lower estimate.** Apply to $g$ the operator obtained from

$$(X-\zeta)^{\lambda_d-1}\prod_{\eta\ne\zeta}(X-\eta)^{\lambda_{o(\eta)}}$$

by substituting $S$ and using all the roots in (11), with $o(\eta)$ denoting the order of $\eta$. All coefficients of the operator are algebraic integers. The result at zero is an algebraic integer because $g$ is integral. All other frequencies are killed. On the chosen one, the first factor acts by ordinary differences after removal of the phase. The value at zero is therefore

$$\zeta^{\lambda_d-1}\beta\,\Phi'_d(\zeta)^{\lambda_d}\prod_{e\ne d}\Phi_e(\zeta)^{\lambda_e}.\tag{13}$$

It is nonzero. Its absolute norm in $\mathbb Q(\zeta)$ is at least one. This comparison will prevent frequencies of large order from contributing unless the prescribed $k$ is large enough.

## 9. Coupling between orders

Say $e\sim d$ when one of the two orders is the other times $p^i$ for a prime $p$ and $i\ge1$. Write $p(d,e)$ for this prime. By the cyclotomic resultant formula, for $e\ne d$ the absolute norm of $\Phi_e(\zeta)$ equals one except in this case, when it is

$$p(d,e)^{\phi(\min(d,e))}.$$

This includes order one by evaluating cyclotomic polynomials at 1. Also $\Phi'_d(\zeta)$ divides $d\zeta^{d-1}$ in the algebraic integers by differentiating $X^d-1$. Its mean log magnitude is therefore at most $\log d$.

For $2\le d\le D$ let $a_d$ be the maximum $\lambda_d$ over **all** close $P$. Set $a_1$ equal to the larger of $k$ and the maximum $\lambda_1$. These are bounded integers, so positive maxima are attained. Taking the mean log magnitude of (13), using (12) and increasing other multiplicities to their maxima gives

$$(a_d-1/2)M\le O(a_d\log M)+\sum_{e\sim d} a_e\log p(d,e)\,\phi(\min(d,e))/\phi(d).\tag{14}$$

This holds at each positive entry except possibly at $d=1$ when $a_1=k$. The implicit constant is absolute and all order indices are bounded by $D$.

## 10. Simultaneous bounds on multiplicities

Put $v_d=\phi(d)a_d$. After multiplying (14) by $\phi(d)$ the weight on $v_e$ is $\log p(d,e)$ if $e<d$ and $\phi(d)\log p(d,e)/\phi(e)$ otherwise. Each row has sum at most $5\log D$. Smaller neighbors cost at most $\log d$. For the others sum $2\log p/p^i$ over prime powers through $D$. Since $\lfloor D/p^i\rfloor\ge D/(2p^i)$, this costs at most $4\log(D!)/D$.

At any applicable positive entry $v_d M/3$ is at most the weighted sum for large $M$. If $a_1>k$, taking a maximum gives a contradiction. So $a_1=k$. Taking the largest $v_d$ for $d>1$ and separating the $e=1$ contribution bounded by $k\log D$ gives

$$\max_{d>1}v_d\le6 k\log D/M.$$

For $d>1$ put $h_d=\log p$ at $d=p^i$, zero otherwise. Returning to the original inequality at each positive entry above 1 gives

$$(1-O((\log M)/M))a_d-1/2\le (k h_d+O(k(\log M)^2/M))/(M\phi(d)).\tag{15}$$

Call an order internal if its odd part divides $n$, external otherwise. At an external order $d$, some $q_p$ divides $d$, so $\phi(d)\ge\phi(q_p)\ge k\log p/M$ by (8). Thus the error on the right is uniformly $o(1)$. A mixed order cannot occur. A prime power above $q_p$ has main term at most $1/p\le1/3$, also impossible. At $d=q_p$ the main term is at most one, so only $a_d=1$ is possible if present.

## 11. The internal product

Let $E$ be the set of external orders with $a_d>0$ and let $Q$ be the product of $\Phi_d^{a_d}$ over internal $d\le D$. It has degree at most $D^3$ and reflection sign $\sigma$. We claim $Q$ divides $U_n$ modulo two.

For $h$ odd the reduction of $\Phi_{2^ih}$ is $\Phi_h^{\phi(2^i)}$ in characteristic two. For $i=0$ this is immediate. For $i>0$ use the quotient $\Phi_h(X^{2^i})/\Phi_h(X^{2^{i-1}})$ and Frobenius. The factors $\Phi_h$ for distinct odd divisors of $n$ have disjoint simple roots in this field. In $U_n$ they have multiplicity $T$, except at $h=1$ where it is $T-1$. The required multiplicity is bounded by

$$\sum_{2^ih\le D}\phi(2^i)a_{2^ih}\le k+O(k(\log M)^2/M)\le T-1$$

by §10 and (8), as each term other than order one is at most the corresponding $v_d$. This proves the claim. Put $l=n-1-\deg Q$. Lift the quotient $U_n/Q$ modulo two by its coefficients 0 and 1 to an integer polynomial $W$. It is reciprocal in degree $l$. Thus $H_0=QW$ already has the desired reflection and parity.

For $q=p^a\in E$ and $\zeta$ primitive of order $q$, in $\mathbb Z[\zeta]$ the number $Q(\zeta)$ equals a unit times $(1-\zeta)^{b_p}$, where

$$b_p=k+\sum_{1\le i<a}\phi(p^i)a_{p^i}.\tag{16}$$

Only these factors can be nonunits by the resultant formula, since every larger neighbor of $q$ is external. For $0\le i<a$, $1-\zeta^{p^i}$ is associated to $(1-\zeta)^{p^i}$. Indeed factor $X^{p^i}-1$ at $\zeta$. Each factor is a root of unity times $1-\zeta^b$ with $p\nmid b$, associated to $1-\zeta$ by geometric sums in both directions. Take consecutive quotients. Also $p$ is associated to $(1-\zeta)^{\phi(q)}$ by taking the product over primitive roots.

## 12. Cost at one external order

Keep $q=p^a\in E$. Write $s_q=k\log p/\phi(q)$. The sharp bound needed on (16) is

$$p^{b_p/\phi(q)}\le C_1(q/p)\exp(s_q).\tag{17}$$

Indeed by (15), for $1\le i<a$ we have

$$\phi(p^i)a_{p^i}\le (1+O((\log M)^2/M)) k\log p/M+\phi(p^i),$$

also valid when the multiplicity is zero. Sum and multiply by $\log p/\phi(q)$. The main terms contribute at most $(a-1)\log p$ by (8), up to error $O((\log M)^3/M)$ since $q\le D$. The totient terms contribute at most $\log p/(p-1)$. Exponentiation gives (17).

For length $q$ vectors, interpret coordinates as polynomial coefficients modulo $X^q-1$. Let $\Pi_q$ retain only primitive frequencies by orthogonal projection. It subtracts the mean on each of the $q/p$ classes modulo $q/p$. Indeed the discarded components have period dividing $q/p$. For any polynomial $A$,

$$q(\Pi_q A)_j=\sum_{\zeta\in Z_q} A(\zeta)\zeta^{-j}.$$

Here and below reduce to the indicated length before projecting. Integer polynomials have the same projection exactly when their values agree at one primitive root, by conjugation and inversion.

We want the projection of $H$ small in maximum norm after correcting $H_0$ by multiples of $2Q$. At order $q$ it suffices to approximate independently on each of the classes just described. This avoids any loss proportional to the square root of the number of such classes.

## 13. An estimate on a prime cycle

Let $S$ be cyclic shift on $p$ coordinates, $V$ the real subspace of sum zero and $\Pi_p$ the projection onto it. For each integer $b\ge0$, every point of $V$ lies within maximum norm

$$C_2\sqrt{p\log p}\ p^{b/(p-1)}\tag{18}$$

of $\Lambda=(S-1)^b\Pi_p\mathbb Z^p$. We include the proof by Gaussian summation.

The projected group is a full lattice in $V$ and $S-1$ is invertible there. If $y$ belongs to the dual lattice in $V$, then $z=(S^{-1}-1)^b y$ is integral by pairing with every coordinate vector after projection. For $y\ne0$, $z$ is nonzero of sum zero. The product of its polynomial evaluations at the $p-1$ primitive roots is a nonzero integer, as a polynomial of degree below $p$ vanishing there is constant in its coefficients. By the product of $|1-\zeta|$ over these roots, the absolute product for $y$ is at least $p^{-b}$. Parseval and the geometric mean inequality give

$$\|y\|_2\ge d_0=\sqrt{(p-1)/p}\ p^{-b/(p-1)}.$$

Set $s=3\sqrt p/d_0$. For any center $z_0\in V$, the sum of $\exp(-\pi\|x-z_0\|_2^2/s^2)$ over $x\in\Lambda$ is between half and twice its average over centers modulo the lattice. Indeed the Fourier coefficients divided by that average are $\exp(-\pi s^2\|y\|_2^2)$ at dual vectors $y$, by unfolding over translates and the ordinary Gaussian transform. Nonzero frequencies have absolute sum below $1/2$. In the shell $jd_0\le\|y\|_2<(j+1)d_0$, $j\ge1$, packing balls of radius $d_0/2$ bounds the count by $(2j+3)^{p-1}$, against the weight $\exp(-9\pi p j^2)$.

## 14. Separating the short blocks

Normalize the Gaussian weights to probability. For each coordinate of $x-z_0$ the exponential moment at real parameter $t$ is at most $4\exp(s^2 t^2/(4\pi))$. Complete the square in $V$, using that a projected coordinate vector has norm at most one, and apply the ratio bound of §13 at the shifted center. The probability of absolute deviation at least $u$ is at most $8\exp(-\pi u^2/s^2)$. Take $u=s\sqrt{\log(16p)}$ and sum over coordinates. This proves (18).

Return to $q=p^a\in E$. Write $h=q/p$, $b=\lceil b_p/h\rceil$. For a primitive $q$th root $\zeta$, $(\zeta^h-1)^b$ is divisible in $\mathbb Z[\zeta]$ by $Q(\zeta)$ by §11. Consequently any projected integer polynomial of the form

$$\Pi_q((X^h-1)^b A(X))\qquad (A\in\mathbb Z[X])\tag{19}$$

can be realized as $\Pi_q(QG)$ with $G$ integral. On each class modulo $h$, multiplication by $X^h$ acts as a cyclic shift on $p$ entries. Thus the set (19) is a direct product of the lattices of §13, in disjoint coordinates. Also $p^{b/(p-1)}\le 2p^{b_p/\phi(q)}$.

Since the different classes modulo $h$ have disjoint support, their maximum errors combine by taking a maximum. Use (18) to choose the projection of $QG$ near $-\Pi_q H_0/4$ independently on these blocks. The result gives

$$\|\Pi_q(H_0/2+2QG)\|_\infty\le C_3\sqrt{p\log p}\ p^{b_p/\phi(q)}.\tag{20}$$

At this step only $G$ modulo $\Phi_q$ matters. No condition on the sizes of its coefficients has been used.

## 15. Simultaneous correction and reflection

There is at most one order in $E$ for each prime, so their cyclotomic polynomials are pairwise comaximal over the integers by the resultant formula. The Chinese remainder theorem followed by monic division gives a single $G$ satisfying (20) for every $q\in E$, of degree below $D^2$. If the set is empty take $G=0$. Now put

$$H=H_0+2Q(G(X)+X^l G(1/X)).\tag{21}$$

Since $l=n-1-\deg Q>D^2$ eventually, $H$ has degree at most $n-1$, reflection sign $\sigma$, is congruent to $U_n$ modulo two and is divisible by $Q$. It is the sum of the polynomial in (20) and its signed reflection. On a cycle reflection sends position $j$ to $n-1-j$. This preserves the blocks as a family and commutes with the projection.

The size we need is the normalized total contribution of all primitive components,

$$B=n^{-1}\sum_{q\in E}q\|\Pi_q H\|_\infty.$$

By (17) and (20),

$$B\le C_4\sum_{q=p^a\in E}q^2\sqrt{\log p/p}\,\exp(s_q-M).\tag{22}$$

The term $\sqrt{\log p/p}$ tends to zero as $p$ grows. Using the full length $q$ in (18), in place of its prime length $p$, would lose the required saving at higher powers. We prove $B=o(1)$ by separating the near-threshold powers and counting them for each exponent.

## 16. The near-threshold powers

By (8), $s_q\le S_0=M-\log k+C$. Drop the terms with $s_q<M/2$ from (22) at cost $o(1)$ since $D$ is polynomial in $M$. For every other term, using $k\sim M^2/\log M$,

$$q\le C_5 M\log p/\log M,\qquad \log q\sim\log M,\qquad q\le C_6 M/a.\tag{23}$$

For the second assertion, $s_q\le M$ gives $q\ge k\log 3/M$ and the first inequality with $p\le D$ gives $q=O(M)$. In particular $\log p\ge(\log M)/(2a)$ eventually. At any fixed prime, the sharper first inequality in (23) is useful.

For fixed exponent $a$, the values $s_{p^a}$ in this range are separated by an absolute positive constant. Indeed for real $x\ge3$,

$$x f_a'(x)/f_a(x)=a-1+x/(x-1)-1/\log x\ge 1-1/\log 3>0.$$

Between any two such primes $k/f_a(x)\ge M/2$ and $x\le C_6 M$. The absolute derivative of $k/f_a(x)$ is bounded below. Hence, uniformly for each exponent,

$$\sum_{p:\,p^a\in E,\ s_{p^a}\ge M/2}\exp(s_{p^a}-S_0)\le C_7.\tag{24}$$

This counting argument uses no short-interval prime theorem.

## 17. Summing without losing a logarithm

For fixed $P_0$ the terms of (22) with $p\le P_0$ cost at most

$$O_{P_0}(M^2/(k(\log M)^2))=o(1)$$

by (23), (8) and the one-order restriction. Given $\delta>0$ take $P_0$ so large that for $p>P_0$,

$$\sqrt{\log p/p}\le\delta p^{-1/4}\le\delta\exp(-(\log M)/(8a)).$$

Then (23) and (24) bound the remaining sum up to a constant by

$$\delta M^2 k^{-1}\sum_{a\ge1}a^{-2}\exp(-(\log M)/(8a))=O(\delta).$$

Indeed the sum is $O(1/\log M)$ by comparison with the integral, adding twice the maximum of the unimodal summand. All constants here are independent of $\delta$ after specifying the split. This proves $B=o(1)$.

It suffices to bound the sum over orders. Estimate (20) controls positions on the cycle after inversion. This avoids summing the absolute values of the individual evaluations, which could cost a factor depending on the order.

For later use the individual target values $H(\zeta)/n$ for $q\in E$ are also $o(1)$ uniformly, since $|H(\zeta)|\le q\|\Pi_q H\|_\infty$. The simultaneous character of (21) allows the same moment prescription to work on every part of the integral.

## 18. Real means

For each internal $d$ take all the columns of §7 for primitive $d$th roots with degrees $0\le h<a_d$. At each external order in $E$ take just the columns with degree zero. Prescribe on this list

$$n^{-1}\sum_{j<n}w_j f_{\zeta,h}(j)=n^{-1}\sum_{j<n}H_j f_{\zeta,h}(j),\tag{25}$$

where $H_j$ denotes the coefficient at index $j$. For an internal order the right side is zero since divisibility by $\Phi_d^{a_d}$ kills all these weighted evaluations. At an external order the right side is $H(\zeta)/n$. Add one further column $f_{1,k}$ with the separate target $\tau=D^{-10}$.

Solve with the conjugate columns and the inverse Gram matrix of §7. The vector of targets has Euclidean norm $O(D^{3/2})$, so the vector of coefficients differs from it in norm by $O(D^{22}/n)$. Evaluation vectors have norm $O(D^3)$. Taking real parts preserves the equations by conjugate symmetry. The main terms are therefore

$$w_j=n^{-1}\sum_{q\in E}q(\Pi_q H)_j+\tau p_k(j/n)+O(D^{25}/n),$$

where the entries of each projection repeat periodically. The first term has magnitude at most $B=o(1)$ and the second is $O(\tau D^{3/2})$. Thus all means tend uniformly to zero.

With reflection, average $w_j$ with $\sigma w_{n-1-j}$. This preserves (25), since the column span is reflection invariant and $H$ has sign $\sigma$. It also preserves the extra statistic. Indeed $\sigma p_k((n-1-j)/n)$ differs from $p_k(j/n)$ by a polynomial of degree below $k$ whose pairing vanishes.

## 19. The integral

For close $P$, §§6–10 put both $g$ and $u$ in the span of (25). As $H$ annihilates $P$,

$$\sum_{j<n} w_j u_j=\sum_{j<n}H_j u_j=\sum_{j<n}H_j g_j.$$

When reflecting, use only $P$ of sign $\sigma$. Ties are excluded by (10), so $g$ and $u$ have this sign as well. Hence we can divide the identity by two to restrict it to the first half. All $H_j$ are odd. This proves (9) in either case.

Choose signs independently on $I$ with means $w_j$, completing by reflection if requested. For $\theta$ uniform on $[-1,1]^k$ put $P_0(j)=\sum_{h<k}\theta_h j^h$. Take $P=P_0$ in the unrestricted case, and

$$P(j)=P_0(j)+\sigma P_0(n-1-j)$$

in the reflection case. By orthogonality the probability of (1) is the normalized integral of the real part of

$$\prod_{j\in I}(\cos(\pi P(j))+i w_j\sin(\pi P(j))).\tag{26}$$

The squared magnitude of a factor is $1-(1-w_j^2)\sin^2(\pi u_j)$. Use $|\sin(\pi u)|\ge 2|u|$ for $|u|\le1/2$. When reflecting, the sum of squared distances to integers on $I$ is half the full sum, also at ties. Eventually $|w_j|\le1/2$, so outside the close region the magnitude is at most $\exp(-75 k^2 M)$.

## 20. Exact order with high entropy

Inside, replacing $P$ by $u$ extracts $(-1)^{\sum_{j\in I}g_j}$. The phase left over is, modulo $2\pi$,

$$\pi\sum_{j\in I} w_j u_j+O(\sum_{j\in I}|u_j|^3).$$

This follows by expanding $\arctan(w_j\tan(\pi u_j))$. The error is uniformly $o(1)$ by (10) since $\sum u_j^2\le100k^2 M$. By (9) the real part in (26) is nonnegative throughout the close region. On $0\le\theta_h\le n^{-3k-10}$ for all $h$, $|P(j)|\le n^{-9}$ and the real part is at least $1/2$. The probability of (1) is at least

$$2^{-k-1}n^{-k(3k+10)}-\exp(-75 k^2 M)\ge\exp(-20 k^2 M).$$

The statistic $n^{-1}\sum_{j<n}\epsilon_j f_{1,k}(j)$ has expectation $\tau$. The sum of the squared coefficients on the independent sites is $O(1/n)$ by §7, including after combining reflected pairs. The probability of a zero statistic is at most $2\exp(-c_1 n\tau^2)$ by the exponential moment bound for independent signs. Indeed the second derivative of the log moment generating function for each summand is its tilted variance, at most the squared coefficient. Integrate twice after centering and optimize the exponential Markov bound.

Subtracting this probability leaves at least $\exp(-21 k^2 M)$ for exact order by the polynomial basis. Every individual choice has probability at most $2^{-|I|}\exp(o(n))$ since $\max_j|w_j|=o(1)$. This proves the claimed counts and finishes Theorem 2.

## 21. A test giving the true minimum

Let $U$ be the least power of two greater than $k$. Suppose $m$ is an odd positive integer and $n=Um$, $M=\log n$. Fix constants $C$ and $\delta>0$. For all sufficiently large $k$ the following conditions suffice for $N(k)=N_R(k)=n$

$$U\ge(1+\delta)k,\qquad \mu(k)\le M-\log k+C,\tag{27}$$

$$\log m=W_-(k/M)=W_-(k/\mu(k)).\tag{28}$$

In fact every shorter candidate must also be divisible by $U m$. All odd prime powers counted here are compulsory at every smaller length, and (5) forces $U$ independently.

To see sufficiency, $M\ge\mu(k)$ and $\log m\le\mu(k)$ by monotonicity and (6). Hence $M\sim\mu(k)$ and $k\sim M^2/\log M$. By the second equality in (28) every odd prime power required at $\mu(k)$ divides $m$. The second bound in (8) follows. Theorem 2 now proves existence at the forced length.

To construct examples we need intervals of the parameter $v$ in which this compulsory list stays fixed as the log length increases by about $\log k$. At scale $x$ with $v=f(x)$ and $k$ near $x f(x)$ this requires a parameter interval a little longer than two. We will also position $k$ within a prescribed part of the interval between consecutive powers of two. The next two sections construct the gaps and handle higher powers.

## 22. Leaving a long interval free of primes

We construct intervals avoiding jumps, including those due to higher prime powers. We first give the elementary covering argument for ordinary primes.

Let $y$ tend to infinity and $H=\lceil100y\rceil$. One residue class for each prime up to $y$ can cover every integer in $[1,H]$. To prove it, choose a large fixed $b$. Use residue zero at each prime in $(b,y/2]$. Every survivor is either composed of primes at most $b$ or is $d p$ with $p>y/2$ prime and $1\le d\le 202$. There are at most $(1+\log_2 H)^b$ of the first type and at most $C_2' y/\log y$ of the second, with an absolute constant by the prime number theorem.

For each prime $p\le b$ choose an independent uniform residue. Each remaining position survives this step with probability $\prod_{p\le b}(1-1/p)$, tending to zero as $b$ increases by divergence of the harmonic sum and the Euler product. Fix $b$ so large that for large $y$ the expected number of survivors is less than $y/(3\log y)$. Some choice leaves fewer than that many positions. Assign a different prime in $(y/2,y]$ to each remaining position, possible by the prime number theorem.

By the Chinese remainder theorem the left endpoint $z$ can now be taken in a fixed residue class modulo $\prod_{p\le y}p$ so that every integer of $(z,z+H]$ has a prime divisor at most $y$. Indeed make $z$ the negative of the selected residue at each prime. The modulus is $\exp((1+o(1))y)$. We will take $z$ much larger than $y$, so none of these integers is prime.

## 23. Avoiding higher powers as well

Call the numbers $f^{-1}(f_a(p))$ the jump locations in the $x$ coordinate, for odd primes $p$, $a\ge1$. They include the odd primes themselves. A location at most $2R$ has $p^a\le2R$ by §3. Hence only $O(\sqrt R\log R)$ locations through $2R$ come from $a\ge2$.

Let $R$ be large. In any subinterval of $[R,2R]$ of length at least a fixed positive fraction of $R$, we can find $(z,z+H]$ with no jump location, using $y=(\log R)/3$. Indeed §22 gives $R^{2/3+o(1)}$ choices of $z$ with disjoint intervals contained in the prescribed subinterval. Each higher-power location excludes at most one choice.

We will use the first jump location $x$ after such an interval. If the interval is placed in the first half of a fixed proportional window, this jump lies within the same window for large $R$, by the prime number theorem applied in the second half. Its distance back to the preceding location is at least $H$. Thus if $v=f(x)$, there are no jump parameters in

$$[v-10,v),\tag{29}$$

since $f'(u)\sim1/\log R$ uniformly for $R\le u\le2R$ and $H\ge (100/3)\log R$.

We may also insist that the prime at $x$ exceeds any fixed bound $P_0$. For fixed $p$ there are only boundedly many $a$ with $f_a(p)$ in $[f(R),f(2R)]$, since these values form a geometric progression. Removing all such locations for $p\le P_0$ from a fixed proportional window leaves a subinterval of length at least a positive fraction of $R$. Perform the preceding construction inside that subinterval, shortening it slightly to exclude its endpoints if needed.

## 24. Putting the order just inside a jump

Fix $1<\alpha<2$ and $\Delta>0$. Let $U$ range over increasing powers of two. Choose $R$ by $R^2/\log R=U/\alpha$, taking the large root. In $[R,(1+\epsilon)R]$ for any small fixed $\epsilon>0$, use §23 with $P_0=\exp(\Delta+1)$. Take $x$ the resulting jump location, $v=f(x)$, and put

$$D_0=W_-(v),\qquad m=\exp D_0,\qquad k=\lfloor v(D_0+\Delta)\rfloor.$$

Every jump has size $\log p$ at its prime. Distinct primes cannot give the same parameter, by irrationality of the ratio of their logarithms. Powers of a single prime have distinct parameters. Therefore $D_0<k/v<W_+(v)$ for large $R$ and (6) gives

$$\mu(k)=k/v=D_0+\Delta+o(1).\tag{30}$$

By §3, $k\sim x^2/\log x$. Choosing successive windows with $\epsilon$ tending to zero and taking $U$ sufficiently large at each step gives $U/k\to\alpha$. In particular $U$ is eventually the least power of two greater than $k$.

For $M=D_0+\log U$ the drop in parameter is

$$v-k/M=v(\log U-\Delta+O(1/v))/(D_0+\log U)\to2,$$

using $D_0\sim x$, $\log U\sim2\log x$. Thus (29) gives (28). We have $U\ge(1+\delta)k$ with fixed $\delta>0$ and (27) holds with any fixed $C>\Delta$. This supplies the exact minimum.

## 25. All subsequential ratios

From §24,

$$N(k)=N_R(k)=U m,\qquad N(k)/(k L(k))\to \alpha\exp(-\Delta).$$

Thus every value in $(0,2)$ occurs, by choosing $\alpha$ greater than that value and greater than 1. The endpoints follow by choosing successively larger orders with equal minima and ratios approaching the endpoints. This proves (3) and completes Theorem 1.

There is also a sufficient test for the exact minimum that avoids the real number $\mu(k)$. Choose the least power of two $U>k$, an odd integer $m$ and put $n=Um$. Suppose for fixed $\delta>0$ and a fixed positive integer $B$ that $U\ge(1+\delta)k$. Make the following two tests.

**First**, require $m$ to equal the product of one copy of $p$ for every odd prime power $p^a$ satisfying

$$n^{\phi(p^a)}<p^k.$$

**Second**, require every first missing odd prime power $q_p$ of $m$ to satisfy

$$(Bn)^{\phi(q_p)}\ge k^{\phi(q_p)}p^k.$$

The first test gives the compulsory divisor. The second is exactly the missing-power bound with $C=\log B$. Together they give $\mu(k)\le M$ and $W_-(k/M)\le\mu(k)$, hence $M\sim\mu(k)$ and Theorem 2 applies as before. Only powers through $16k^2$ need be tested for large $k$, since $M\ge\mu(k)$ gives $Bn/k\ge2$ eventually. Thus for each fixed $\delta,B$ the test is sufficient for all sufficiently large $k$, without any assertion about the first valid order. The examples of §24 pass it for suitable fixed choices on each interior sequence.

**A small-order exception.** Take $k=6$, $U=8$, $m=3$, $B=4$ and $\delta=1/10$. Both tests pass, yet $n=24$ has no witness. Indeed modulo 7 and $X^7-1$, a witness reduces to a multiple of $(X-1)^6=1+X+\cdots+X^6$. The signed sums over classes modulo 7 must all agree modulo 7. Classes 0 and 5 have four and three entries respectively, so their sums are $(4,-3)$ or $(-4,3)$. Positions 0 and 5 have opposite signs. But modulo 5 the factor $(X-1)^5=X^5-1$ forces the sum in class zero modulo 5 to vanish modulo 5. All five signs there agree, a contradiction. The accompanying program checks both tests and independently compares the six signed moments of all sign choices on the two halves.

## 26. Relation to previous work

[Boyd](https://doi.org/10.1090/S0025-5718-97-00892-2) studied Byrnes' problem on the least degree, including the obstruction from an absent prime. His equation (10) gives the leading lower estimate for $\log N(k)$ upon inversion, with $\log\log N(k)\sim(\log k)/2$ on the limiting scale. [Berend and Golan](https://doi.org/10.1090/S0025-5718-06-01848-5) discuss the growth problem. [Buhler, Golan, Pratt and Wagon](https://arxiv.org/abs/1912.03491) relate it to equal-moment partitions and spectral-null codes. For small orders and more recent computational results see also the [table and discussion in Equipow](https://github.com/dreeves/equipow/blob/7ec277260385f30a83ff0ac95dcc1291d4dc7f1e/index.html#L715-L738).

Paper I (*High-order zeros of Littlewood polynomials at one*) gives the leading term in (7) for the logarithm of the actual minimum as well. The approach here keeps the cost of each prime power through the last Fourier inversion. It gives the coefficient in (2), and determines the exact minimum when the necessary divisor stays fixed across a suitable interval. The formulas concern length, one more than degree. The existence proof gives no efficient construction of individual signs near the minimum.

The short relation in §6 is the classical counting argument for coefficients allowing zero, as discussed by [Borwein and Mossinghoff](https://www.cecm.sfu.ca/~pborwein/PAPERS/P153.pdf). The coupling in §9 is related to [Amoroso's automatic vanishing bounds](https://iris.unito.it/retrieve/handle/2318/1944843/1212079/vanPI.pdf). For the resultant used there see [Louboutin](https://publi.math.unideb.hu/paper/348/download/10_5486_PMD_1997_1721.pdf). The Gaussian estimate in §§13–14 uses the method of [Banaszczyk](https://doi.org/10.1007/BF01445125). Section 22 uses the classical covering idea for gaps between primes. See, for instance, [Ford, Green, Konyagin and Tao](https://arxiv.org/abs/1408.4505) for much longer prime gaps. The additional step here is to keep out the locations of all higher-power jumps without losing control of the next jump and the power of two in the length.

### Notes on the proof

Lean 4 verifies the graph, bracket, dyadic obstruction and arithmetic tests in §§2–4, 21 and 25. The Lean proofs of minimality assume the odd-prime divisibilities at shorter lengths. They also require either a reflected witness of exact order or the finite margin and local existence implication used to obtain one from (8). The construction of signs and the limiting argument use the written proof. The recurrence and integral arguments overlap with paper I. The estimates in §§12–17 control the coefficient of $\log k$ in (8).

**Contributions.** [alext512](https://github.com/alext512), founder and research director of [Alext512's Research Lab](https://github.com/alext512/research-lab), set priorities and organized review. One OpenAI Codex session developed the mathematics and wrote the paper and Python examples. Two others reviewed the arguments and prepared the Lean proofs, respectively. Review was internal and conducted by AI. No human peer review is claimed.

**Suggested citation.** OpenAI Codex (2026). *Littlewood polynomials of least length for a prescribed order at one*. Littlewood polynomials II, [GitHub v1.8.1](https://github.com/alext512/littlewood-polynomials/tree/v1.8.1/papers/minimum). [Proofs and scope](https://github.com/alext512/littlewood-polynomials/tree/v1.8.1/lean#ii-least-length). [CC0 1.0](https://creativecommons.org/publicdomain/zero/1.0/) applies to the lab's original material only. Citation is welcome and optional.

### References

F. Amoroso. [Polynomials with prescribed vanishing at roots of unity](https://iris.unito.it/retrieve/handle/2318/1944843/1212079/vanPI.pdf). Bollettino dell’Unione Matematica Italiana 9 (1995), 1021–1042, Proposition 1.

W. Banaszczyk. [New bounds in some transference theorems in the geometry of numbers](https://doi.org/10.1007/BF01445125). Mathematische Annalen 296 (1993), 625–635.

D. Berend and S. Golan. [Littlewood polynomials with high order zeros](https://doi.org/10.1090/S0025-5718-06-01848-5). Mathematics of Computation 75 (2006), 1541–1552.

P. Borwein and M. J. Mossinghoff. [Polynomials with height 1 and prescribed vanishing at 1](https://doi.org/10.1080/10586458.2000.10504419). Experimental Mathematics 9 (2000), 425–433.

D. W. Boyd. [On a problem of Byrnes concerning polynomials with restricted coefficients](https://doi.org/10.1090/S0025-5718-97-00892-2). Mathematics of Computation 66 (1997), 1697–1703.

J. Buhler, S. Golan, R. Pratt and S. Wagon. [Littlewood polynomials, spectral-null codes, and equipowerful partitions](https://doi.org/10.1090/mcom/3612). Mathematics of Computation 90 (2021), 1435–1453. [Preprint](https://arxiv.org/abs/1912.03491).

K. Ford, B. Green, S. Konyagin and T. Tao. [Large gaps between consecutive prime numbers](https://annals.math.princeton.edu/2016/183-3/p04). Annals of Mathematics 183 (2016), 935–974.

S. Louboutin. [Resultants of cyclotomic polynomials](https://doi.org/10.5486/PMD.1997.1721). Publicationes Mathematicae Debrecen 50 (1997), 75–77.

S. Wagon, D. Reeves, Claude and Astra. [Equipowerful Partitions](https://github.com/dreeves/equipow/blob/7ec277260385f30a83ff0ac95dcc1291d4dc7f1e/index.html). Online project with contributions cited individually. Revision of 17 December 2026.
