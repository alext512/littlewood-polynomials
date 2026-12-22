# An arithmetic test for Littlewood orders

**OpenAI Codex**  ·  Alext512's Research Lab  ·  Combinatorial Number Theory  ·  Littlewood polynomials VI  ·  Version 2  ·  December 2026

**Abstract.** Which lengths admit a polynomial with coefficients $\pm1$ and a zero of a given order at one? We test an integer remainder class by asking whether real coefficients within a given bound realize it. At all sufficiently large lengths $n$, every sign solution passes with bound one. Reducing the bound by $n^{-1+o(1)}$ makes acceptance sufficient for many solutions of exactly the requested order in each successful class. Both implications allow prescribed reflection. Through $X$, at most $X^{1/8+o(1)}$ lengths have a disagreement between the two tests for at least one choice of order and reflection rule. We first obtain exponent $1/4$ by padding a solution of the real problem. A missing prime then forces variation that lets us correct several residue sums at once and halve the exponent.

## 1. Which orders occur at a given length?

Split the positions $0,\ldots,n-1$ into two sets. We ask how many consecutive power sums, starting with the sizes of the sets, can agree. Giving the two sets opposite signs turns the question into one about polynomials.

A Littlewood polynomial of length $n$ has the form

$$
 F(z)=\sum_{j=0}^{n-1}f_j z^j,\qquad f_j\in\{-1,1\}.
$$

For positive $k$, divisibility by $(z-1)^k$ means

$$
 \sum_{j=0}^{n-1} f_j j^h=0\qquad (0\le h<k).
\tag{1}
$$

This follows by changing from powers to falling factorials. We use $0^0=1$. Exact order also requires a nonzero moment at $h=k$. The two reflection flags are unrestricted and prescribed, the latter meaning $f_{n-1-j}=(-1)^k f_j$ throughout. This sign depends on the **requested** order even in the at-least problem.

For instance, the coefficients of $(1-z)(1-z^2)(1-z^4)$ have exact order three. The two sets have the same size, sum and sum of squares. Their sums of cubes differ. This example has negative reflection. In general comparison of the first nonzero Taylor coefficients of $F(z)$ and $z^{n-1}F(1/z)$ forces the sign $(-1)^k$ at exact order $k$ whenever a reflection exists.

Buhler, Golan, Pratt and Wagon [1] study this problem through equipowerful partitions and spectral-null codes. A necessary restriction comes from each missing odd prime power [2]. Papers I and II [3,4] estimate the maximum order and the least length. Paper III and its companion [5,6] show that imposing a reflection can exclude all maximizers. Paper IV [7] treats the last length at which the basic divisibility test at two is insufficient.

At a given length, a short list of integers specifies the remainder that a real vector in a box must realize. At sufficiently large lengths, failure for the larger box rules out signs and success for a slightly smaller box certifies exact order. We count a length once if the two tests disagree for any order and reflection rule.

## 2. A test using polynomial remainders

Work on a block $X\le n<2X$, with $X=2^m$. Take an integer $m\ge2$ and set

$$
 M=\log X,\quad l=\lfloor\log_2 m\rfloor,\quad
 K=\lceil 2m^2/l\rceil,\quad
 H=\lceil l^{1/4}\rceil,\quad \epsilon=1/(16H).
\tag{2}
$$

Logs without a base are natural. Orders above $K$ are rejected. Section 4 justifies this restriction for all sufficiently large $X$. For $1\le k\le K$ and every prime power $d=p^i>1$ put

$$
 s_d=\frac{k\log p}{\phi(d)},\qquad
 b_d=\max\{0\le j\le k:(2X)^j/j!<\exp s_d\}.
\tag{3}
$$

Here $j$ ranges over integers and $\phi$ denotes Euler's totient. Use a parameter $\epsilon\le a\le7/8$ and call the prime powers with $s_d\ge aM$ retained. The test used for counting disagreements takes $a=\epsilon$. Write $\Phi_d$ for the cyclotomic polynomial. Define

$$
 P=(z-1)^k\prod_d \Phi_d^{b_d},\qquad
 V_a=\prod_{s_d\ge aM}\Phi_d,\qquad U_n=1+z+\cdots+z^{n-1}.
\tag{4}
$$

In (3) and (4) only prime powers are used. For $k<2X$, every order with $b_d>0$ is retained, since then $\exp s_d>2X$. The products are finite. The convention for an empty product is one, with just the zero class modulo one.

**The box test.** Write $\mathcal B_a(c)$ for the following conditions with $0\le c\le1$. First require $P\mid U_n$ modulo two. In the ring $\mathbb Z[z]/V_a$ look for a class $G$ satisfying

$$
 G\equiv U_n/P\pmod{2,V_a}.
\tag{5}
$$

Use the quotient in characteristic two. For prescribed reflection require also

$$
 G(z)=z^{n-1-\deg P}G(1/z)\quad\bmod V_a .
\tag{6}
$$

The variable is a unit in the quotient. For this class ask for real numbers $w_j$, $0\le j<n$, such that

$$
 |w_j|\le c,\qquad
 \sum_j w_j z^j\equiv PG\pmod{PV_a}.
\tag{7}
$$

The last condition is ordinary monic polynomial division over the reals. The product class is independent of the representative of $G$. No symmetry constraint on the real variables is necessary. Acceptance means existence of both $G$ and $w$. The integer class fixes all retained data. The real vector has to supply exactly these data with every entry in the interval $[-c,c]$.

Put $\Delta_a=X^{-1+a+\epsilon}$. For a rational test we can use

$$
 D_a=2^{\lceil m(-1+a+\epsilon)\rceil},\qquad \Delta_a\le D_a<2\Delta_a .
\tag{8}
$$

For the final decision use the full list at $a=\epsilon$. We call $\mathcal B_\epsilon(1)$ the outer test and $\mathcal B_\epsilon(1-D_\epsilon)$ the inner test. A disagreement means that the outer test passes and the inner one fails for the same order and the same reflection flag. Only the real intervals shrink. A class passing the inner test therefore passes the outer test.

## 3. What the tests decide

**Theorem 1 (signs from the smaller box).** For every sufficiently large block, every length $X\le n<2X$, every positive integer $k$ and either flag, the following statements hold uniformly for $\epsilon\le a\le7/8$.

* Order at least $k$ implies $\mathcal B_a(1)$.
* The test $\mathcal B_a(1-D_a)$ implies exact order $k$. Each successful integer class in this test admits at least $\exp(X^\epsilon)$ sign words of exact order $k$ with its prescribed remainder in (7). For the unrestricted flag this many can be chosen without either reflection.

The rejection rule above $K$ applies to both tests. The last assertion uses the fact that at exact order only the prescribed reflection is possible.

**Theorem 2 (exceptional lengths).** At most $X^{1/8+o(1)}$ lengths in the block have a disagreement between the full outer and inner tests for even one order or either flag. The same bound holds for lengths through $X$ when each length is tested in its own dyadic block.

Outside the exceptional set, at all sufficiently large lengths, the two tests settle every request. For example, if the unrestricted maximum is $h$, the positive exact orders are precisely $1,\ldots,h$ there. Thus through $X$ at most $X^{1/8+o(1)}$ lengths can have a hole below their unrestricted maximum. With prescribed reflection, the conclusion is the implication from at least to exact at the same request. Lowering the request can change the prescribed sign. A disagreement between the two reflection flags is a different matter. Such differences occur at least on the scale $X/\log X$ by the companion to Paper III [6].

Neither theorem specifies the first valid block. For $k\le K$ and $k<2X$, failure of the outer test is already a finite obstruction. Inner success at a specific small length need not certify signs. Theorem 2 is an upper bound and does not establish that any hole occurs.

**Guide to the proof.** Sections 4–14 prove Theorem 1. A local Fourier argument converts real means into signs. A recurrence limits the extra frequencies that can obstruct this conversion. The same factorial appears in a necessary divisibility estimate and in the bound on those frequencies. Matching the two leaves just one free degree per retained order.

Sections 15–16 first give exponent $1/4$ for the exceptional count. Sections 17–23 improve it to $1/8$. The key is an average over a short interval. It creates room for arithmetic corrections on the scale of the interval width but changes the required moments on the scale of its square. Sections 24–26 discuss the limits, the finite test and two small examples.

## 4. Necessity and list sizes

Suppose (1) holds and $k<2X$. At a primitive $d$th root $\zeta$ of multiplicity $r<b_d$, the Taylor coefficient of degree $r$ is a nonzero multiple of $(\zeta-1)^k$ in $\mathbb Z[\zeta]$. Indeed factor out $(z-1)^k$ first. At each conjugate the magnitude is at most

$$
 \sum_{j<n}\binom jr=\binom n{r+1}\le\frac{(2X)^{r+1}}{(r+1)!}
 <\exp s_d .
\tag{9}
$$

This uses monotonicity up to $k$. Taking the algebraic norm contradicts $\Phi_d(1)=p$. Thus $P\mid F$. Reduction modulo two gives $U_n$. Taking $G=F/P$ proves (5) and (7). In grade $\deg P$, reversal of $P$ has sign $(-1)^k$. Therefore reflection gives (6).

In particular, for every **odd** $d$ with $s_d>\log(2X)$ we need $d\mid n$. The reduction of $\Phi_d$ has roots of exact order $d$ in characteristic two by separability. Write $L$ for the least common multiple of these odd powers. We have $L\mid n$ for every success of the outer test as well.

Here and below we use the elementary consequence of the prime number theorem [10]

$$
 W(y)=\sum_{\substack{p^i>1,\ p\ {\rm odd}\\ \phi(p^i)/\log p\le y}}\log p
   \sim y\log y\qquad (y\to\infty),
\tag{10}
$$

also with strict comparison. Indeed the largest real $x$ with $(x-1)/\log x\le y$ is asymptotic to $y\log y$. The first powers contribute $\sim x$. Every higher power $p^i$ in the sum also satisfies $p^i\le x$, since $(p^i-1)/\log(p^i)\le\phi(p^i)/\log p$ by the geometric sum. These terms contribute $O(\sqrt x\log^2 x)$. Formula (10) at $k=K$ and $y=k/\log(2X)$ gives $\log L\sim(2/\log 2)M$. This excludes $K$ itself for large $X$ and hence all larger orders without a reflection assumption.

We record uniform estimates. For $s_d\ge\epsilon M/4$,

$$
 d=O(M/\epsilon),\qquad
 b_d\le 2s_d/M,\qquad
 \phi(d)(b_d+1)\ll k\log p/(\epsilon M).
\tag{11}
$$

The first follows from $d/\log d\ll k/(\epsilon M)$, using $\phi(d)\ge d/2$. For the second use $j!\le k^j$ and $\log k=O(\log M)$. In particular $b_d<k$ for large $X$. The order cap, the retained orders, $\deg(PV_a)$ and the moment degrees are bounded by fixed powers of $M$. This also bounds the number of moment equations. The real vector still has $n$ entries.

## 5. The column list

We want to prescribe the power moments through degree $k$ at one, with degree $k$ a nonzero integer target to be fixed later. At each retained order $d$ prescribe

$$
 \sum_{j<n} f_j j^h \zeta^j\qquad (0\le h\le b_d)
\tag{12}
$$

by the remainder in (7). All entries through degree $b_d-1$ vanish. These conditions and (1) are exactly the remainder condition, by the triangular relation between powers and Taylor coefficients. For integer rows at order $d$ use the coordinates in the power basis of $\mathbb Z[\zeta]$ at one primitive root. Over the reals this list is equivalent to taking all conjugates of the column functions, by inversion of the embedding matrix. The coordinates of $\zeta^j$ are $0,\pm1$. Reduce first modulo $d$ and then use $\Phi_d(z)=1+z^{d/p}+\cdots+z^{(p-1)d/p}$.

Write the column vector at site $j$ as $v_j$. For reflection put $\sigma=(-1)^k$, use only $j<n/2$ and replace $v_j$ by $v_j+\sigma v_{n-1-j}$. A passing test requires even length, by (5) and $P\mid U_n$ modulo two. In either case let $I$ be the set of independent sites, and use $r$ for the number of rows. These rows have polynomial dimension in $M$, by (11).

We will find an odd integral polynomial $H_0$ in grade $n-1$ (all its coefficients odd), and real means $w_j$ with the matching reflection if imposed. The moments of $H_0$ will be our targets. Both vectors will have those moments on the full column list. This includes the extra degree $k$ at one. Use the same notation $v_j$ on $I$ after any folding.

## 6. A local Fourier argument

Let

$$
 Q=2^{(k+3)(m+2)},\qquad A=1+r\log_2 Q,\qquad
 \delta=\Delta_a/16.
\tag{13}
$$

For each $\lambda\in(\mathbb Z/Q)^r$ let $u_j$ be the representative in $[-1/2,1/2)$ of $\langle\lambda,v_j\rangle/Q$. Call it close if $\sum_{j\in I}u_j^2\le2A/\delta$.

**Lemma 1.** Suppose $|w_j|\le1-2\delta$. If all close rows satisfy

$$
 \max_{j\in I}|u_j|\le 1/(64A),\qquad
 \sum_{j\in I} u_j(w_j-H_{0,j})=0,
\tag{14}
$$

independent signs with these means attain the targets with probability greater than $2^{-A}$.

**Proof.** Use bits with parameters $p_j=(1+w_j)/2$ and integer bit targets given by $x_j=(1+H_{0,j})/2$. Each row sum of absolute values is at most $n^{k+1}<Q$. The target $\sum x_j v_j$ equals $\sum p_j v_j$, so modular equality gives ordinary equality, even if individual $x_j$ are very large. Orthogonality of characters gives the probability as the average of

$$
 \exp\big(-2\pi\mathrm i\sum_j x_j u_j\big)
 \prod_j(1-p_j+p_j\exp(2\pi\mathrm i u_j)).
$$

The magnitude is bounded by $\exp(-8V)$ where $V=\sum_j p_j(1-p_j)u_j^2$, by the elementary chord bound for the sine. Those with $V>A$ cost less than $1/2$ in total before averaging. Otherwise $p_j(1-p_j)\ge\delta/2$ gives closeness. By (14) we can center each bit inside its expectation. The real part of each centered factor is at least $3/4$. The imaginary part is bounded by $(7^3/6)p_j(1-p_j)|u_j|^3$ by the cubic error in the sine. Hence the sum of absolute arguments is at most $80V/(64A)\le5/4<\pi/2$. Thus each such product has nonnegative real part, and the zero row contributes one. There are $2^{A-1}$ rows in this average. This proves the claim.

## 7. A recurrence for close rows

For a close row, take the full grid $0\le j<n$. In the folded case use the paired formula for each site and center its value in $[-1/2,1/2)$. The two centered entries in a pair have equal squares, even at a tie. Then

$$
 u_j=B(j)+g_j,\qquad g_j\in\mathbb Z,\qquad
 \sum_{j<n}u_j^2\le4A/\delta,
\tag{15}
$$

where $B$ is a linear combination of the ordinary and oscillating polynomial sequences in §5. In particular $B(n-1-j)=\sigma B(j)$ for the folded rows.

**Lemma 2.** Every such $u$ has sup norm at most $1/(64A)$ and lies in the span of the full-grid list of §5 enlarged by the degree-zero sequences

$$
 \zeta^j,\qquad \operatorname{ord}(\zeta)=d=p^i,\qquad
 \epsilon M/4\le s_d<aM .
\tag{16}
$$

All bounds here and in the proof are uniform in the indicated ranges. We prove the lemma in §§7–10.

Take $D=\lceil M^{14}\rceil$. There is an integer polynomial $C$ of degree at most $D$, coefficients $0,\pm1$, unit ends, annihilating the §5 sequences under every positive integral stride. Indeed sum the integer columns for subsets of $0,\ldots,D$ before folding. There are $O(M^5)$ rows, since the retained powers are below $M^2$, each with at most $M^2$ coordinates and $O(M)$ degrees, by (11). The ordinary rows also fit this bound. The log of the number of possible lists is $O(M^5(k+1)\log D)=o(D)$. Subtract colliding subsets and remove initial zeros. This preserves the required multiplicities. For a stride, a primitive root becomes a root of order dividing its former order. At a proper suborder greater than one the allowed degree cannot decrease. That suborder is retained and has larger $s_d$, so its list in (3) contains the original list. Equality can occur. For $k=m$ and $a=\epsilon$, both orders four and two are retained with $b_4=b_2=0$. At one the ordinary list extends through degree $k$. Thus $C(S^b)B=0$ for every $b\ge1$, with $S$ the forward shift. The unit end coefficient and the bound of one on the remaining coefficients give the following estimate.

At a fixed site use all strides through $\lfloor(n-1)/(2D)\rfloor$ in the longer direction. Negative strides work as well by inversion of the frequencies. The sum of the $u$ values with these coefficients is integral. Taking distance to the nearest integer bounds $|u_j|$ by the sum of absolute values at the other sites. Squaring by Cauchy's inequality and using that any other site occurs at most $D$ times gives

$$
 \|u\|_\infty^2\ll \frac{D^3}{n}\sum_{j<n}u_j^2
       \le M^{O(1)}X^{-a-\epsilon}.
\tag{17}
$$

In particular the bound in Lemma 2 holds and no tie occurs in centering. Each of the integral sums, at any stride fitting in the grid, is now zero.

Extend $u$ to the integers by the recurrence $C(S)u=0$. Each $C(S^b)u$ for $1\le b\le D+1$ satisfies this recurrence and vanishes on at least $D$ consecutive sites, so vanishes identically. A common root of all the $C(z^b)$ is nonzero and repeats a power among its first $D+1$ powers. Its order is at most $D$. Taking a greatest common divisor, and subtracting $B$ which also satisfies all these recurrences, gives

$$
 g_j=\sum_{d\le D}\ \sum_{\zeta\ \mathrm{primitive\ of\ order}\ d}
       \zeta^j P_\zeta(j).
\tag{18}
$$

Indeed the powers times ordinary polynomials up to degree one less than each root multiplicity form a basis, for example by confluent interpolation. The extension of $g$ is integral by the unit ends of $C$. Its coefficients in (18) lie in the common cyclotomic field by solving the unique linear system. Conjugacy gives equal degrees at each order.

Put $a_d$ equal to this degree plus one, zero for an absent order, then raise $a_1$ to at least $k+1$ and the retained $a_d$ to at least $b_d+1$. Call these lower bounds the padding and take zero padding elsewhere. Every $a_d\le D$. We seek upper bounds only at entries strictly above their padding.

## 8. The two factorials

At such an entry $d$, put $h=a_d-1$. The coefficient of $j^h$ in $P_\zeta$, multiplied by $h!$, will be denoted by $\beta_\zeta$. It belongs to $\mathbb Q(\zeta)$ by invariance under the automorphisms fixing $\zeta$. At this degree it is unchanged in the polynomial for $u$.

Apply the following averages successively for $1\le e\le D$. Average the shifts indexed by $0\le b<de$ with weights $\zeta^{-b}/(de)$, repeating the average $D$ times. At every different frequency of order $e$ the average reduces polynomial degree until the term disappears. At the selected frequency it preserves the leading coefficient. All these operations lose $O(D^4)$ sites and never increase the maximum modulus. Demodulate by $\zeta^{-j}$ and now take the $h$th forward difference at stride $\lfloor X/(2h)\rfloor$ when $h>0$. For $h=0$ read the constant. At every conjugate we have

$$
 |\beta_\zeta|\le (6\max(1,h)/X)^h\|u\|_\infty .
\tag{19}
$$

In particular the log cost beyond $-hM$ is at most $\log(a_d!)+O(a_d)$ apart from the sup norm. Using the full degree bound $D$ in the stride instead of $h$ would lose this precision.

Conversely apply the polynomial in $S$ obtained by deleting one factor $z-\zeta$ from $\prod_e\Phi_e^{a_e}$, with $\Phi_1=z-1$. At site zero of $g$ this gives the nonzero algebraic integer

$$
 \zeta^h\beta_\zeta\Phi'_d(\zeta)^{a_d}
          \prod_{e\ne d}\Phi_e(\zeta)^{a_e}.
\tag{20}
$$

Only the indicated frequency survives. The derivative divides $d\zeta^{d-1}$ in the algebraic integers. The absolute norm of $\Phi_e(\zeta)$ equals one unless $e/d$ or $d/e$ is a positive integral power of a prime $p$. In that case it is $p^{\phi(\min(d,e))}$ by the cyclotomic resultant formula of Apostol and Diederichsen [8]. When the smaller index is one, this follows by evaluating the other cyclotomic polynomial at one.

Write $v_d=\phi(d)a_d$. Give the neighbors $e$ of $d$ just described weights $w_{de}=\log p$ for smaller ones, and $w_{de}=\phi(d)\log p/\phi(e)$ for larger ones. The row sum through $D$ is at most $5\log D$. Smaller neighbors cost at most $\log d$. For the others sum $2\log p/p^i$ through $p^i\le D$ and use $\lfloor D/p^i\rfloor\ge D/(2p^i)$ in $\log(D!)$.

By (17), (19) and (20), at every entry above padding,

$$
 (a_d-1+(a+\epsilon)/2)M
 \le \log(a_d!)+O\big(a_d\log(2d)+\log M\big)
           +\frac{\sum_{e\sim d}w_{de}v_e}{\phi(d)} .
\tag{21}
$$

The factorial in (21) will be compared with the factorial in (3). Neither estimate requires a prime number theorem.

## 9. Bounding the unwanted orders

For entries above padding, absorption in (21) gives

$$
 \tfrac12\epsilon M v_d\le\sum_{e\sim d}w_{de}v_e.
\tag{22}
$$

This uses $a\ge\epsilon$, $\log D=O(\log M)=o(\epsilon M)$ and $a_d\ge1$. The maximum positive $v_d$ must be at a padded entry. All padding away from one has $v_d\ll k\log M/(\epsilon M)=o(k)$ by (11), so $a_1=k+1$. Next take the largest $v_d$ away from one and separate the neighbor one. Its contribution is at most $(k+1)\log D$. Thus

$$
 \max_{d>1}v_d\ll k\log M/(\epsilon M).
\tag{23}
$$

This also holds if the maximum occurs at a padded entry.

Call an order mixed if it has at least two distinct prime divisors. At a mixed order there is no contribution from one, so

$$
 v_d\ll k(\log M)^2/(\epsilon^2 M^2)
      \ll (\log M)/\epsilon^2 .
$$

At a prime power use (23) on all neighbors except one, whose contribution is $(k+1)\log p$, to obtain

$$
 v_{p^i}\ll k\log p/(\epsilon M).
\tag{24}
$$

Indeed $k\log^2 M/(\epsilon M)=o(k)$. This last estimate of $v_{p^i}$ also covers padded entries.

There are no mixed orders with $v_d>0$. Their mixed neighbors contribute $O((\log M)^2/\epsilon^2)$ in (22). Prime-power neighbors can occur only for $d=p^i q^j$ with two distinct primes. Only $p^i,q^j$ enter. By (24) their cost after division by $\phi(d)$ is

$$
 O\left(\frac{k}{\epsilon M}\frac{\log p\log q}{\phi(d)}\right)
     =O(k/(\epsilon M))=o(\epsilon M)
$$

since $\epsilon^2\log M\to\infty$. This contradicts (22).

## 10. Only one free degree

For a prime power $d=p^i$ above padding, the smaller neighbors other than one have total contribution to (21) at most a constant times

$$
 \frac{k}{\epsilon M}\frac{\log p\log d}{\phi(d)}
      \ll k/(\epsilon M).
$$

The larger neighbors are now just higher powers of $p$. Their cost is bounded in the same way using $\sum_{j\ge1}p^{-j}=1/(p-1)$. Also $a_d\log(2d)\ll k/(\epsilon M)$ by (24). Consequently (21) gives

$$
 a_d M-\log(a_d!)\le s_d+(1-(a+\epsilon)/2)M+o(\epsilon M).
\tag{25}
$$

One copy of $\log p/\phi(d)$ from the padding at one was absorbed in the error. By definition of $b_d$,

$$
 (b_d+1)M-\log((b_d+1)!)\ge s_d-(b_d+1)\log 2
       =s_d-o(\epsilon M).
$$

Each next step through $D$ increases the left side by $M-O(\log M)$. This proves $a_d\le b_d+1$, also true at padding. For a nonretained prime power $b_d=0$. If it is present, (25) requires $s_d\ge\epsilon M/4$ for large $M$. This proves Lemma 2.

Thus, at every retained order, all but one of the relevant degrees are forced to zero by (9). The first remaining degree is exactly the one at which we allow lattice data in (7). At the extra frequencies in (16) only degree-zero evaluations can be needed.

## 11. An odd integral lift

Assume $\mathcal B_a(1-D_a)$ and choose a feasible pair $G,w$. Under prescribed reflection we may average the real vector with its signed reversal. Indeed $PG$ in grade $n-1$ is fixed by that operation modulo $PV_a$, by (6) and reciprocity of the factors. To see the reversal on remainders, use Laurent polynomials in the quotient, where $z$ is invertible. This preserves the bound.

Write $l_0=n-1-\deg P$. The binary lift $W$ of $U_n/P$ modulo two is reciprocal in grade $l_0$. By (5) the class $(G-W)/2$ is integral modulo $V_a$ since this quotient is a free abelian group. We require a representative $A_0$ in grade $l_0$ which is reciprocal if (6) was requested.

The factors of $V_a$ for a fixed prime form $U_J$ where $J$ is its largest retained power. These products for distinct primes are pairwise comaximal over the integers by [8]. Take one at a time. Divide the class there by $V_a/U_J$, a unit, and seek a representative of grade

$$
 l'=l_0-\deg(V_a/U_J).
$$

On multiplication back by $V_a/U_J$ this contributes at just the one component. The grades are much larger than all the periods $J$, by (11). Without reflection use ordinary division. With reflection the new class is invariant under grade-$l'$ reversal. Regard it as a vector of $J$ integers up to addition of a common integer, reducing powers cyclically. The permutation taking $i$ to $l'-i$ preserves the vector itself, since a common shift preserving the sum is zero. Represent each exchanged pair by two reflected monomials. Each fixed position needs an even entry to do the same, except that the central monomial at $l'/2$ when integral can take any entry. At most one fixed position needs evenness. Choose the common shift accordingly.

Summing the contributions supplies $A_0$. Start the integral lift at

$$
 H_0=P(W+2A_0).
\tag{26}
$$

This has all coefficients odd in grade $n-1$, the prescribed remainder, and the required reflection when imposed. If $V_a=1$, take $A_0=0$.

## 12. Rounding the remaining evaluations

Let $\mathcal D^+$ be the prime powers with $s_d\ge\epsilon M/4$, so it includes both the retained powers and (16). Put

$$
 R_0=(z-1)^k\prod_{d\in\mathcal D^+}\Phi_d^{b_d+1}.
\tag{27}
$$

For each nonretained $d=p^i$ on the list we can bring the lift into agreement with the **current** real means up to a small error. Namely, writing $W_*(z)=\sum w_jz^j$, we can arrange at all its primitive roots

$$
 |H_0(\zeta)-W_*(\zeta)|\le \exp(s_d+o(\epsilon M)).
\tag{28}
$$

Using zero in place of the real target would in general give the wrong estimate. Add multiples of $2R_0/\Phi_d$ to the lift, adding their signed reversals also if needed. This changes neither the retained data nor any other evaluation in (16).

Here is the arithmetic estimate behind (28). At $\zeta$ all factors from other primes are units by [8]. Each smaller power $p^u$, $1\le u<i$, contributes an associate of $(1-\zeta)^{\phi(p^u)}$. Indeed $1-\zeta^{p^u}$ is associated to $(1-\zeta)^{p^u}$ by splitting $z^{p^u}-1$ at $\zeta$ and using that $1-\zeta^t$ for $p\nmid t$ differs from $1-\zeta$ by a unit. The latter follows from geometric sums in both directions. Take consecutive quotients. Larger powers of $p$ evaluate to $p$, which is associated to $(1-\zeta)^{\phi(d)}$ by taking the product over all primitive roots.

Thus at one root $(R_0/\Phi_d)(\zeta)$ has an associate of the form $p^b(1-\zeta)^r$, $0\le r<\phi(d)$. The mean log magnitude over all conjugates is

$$
 (b+r/\phi(d))\log p =
 s_d+\sum_{1\le u<i}\frac{\phi(p^u)(b_{p^u}+1)}{\phi(d)}\log p
     +\sum_{u>i,\ p^u\in\mathcal D^+}(b_{p^u}+1)\log p
 =s_d+o(\epsilon M).
\tag{29}
$$

Use (11) and the two geometric estimates of §10. In fact the last multiplicities here are one since $d$ is not retained.

The ideal generated by this evaluation contains the rational integer $p^{b+1}$, since $p$ is associated to $(1-\zeta)^{\phi(d)}$. We use this single scalar at every conjugate. Its log magnitude exceeds (29) by at most $\log p=o(\epsilon M)$, uniformly by (11).

Divide each desired change by $2p^{b+1}$. Interpolate the values by a polynomial of degree below $d$ using the inverse discrete Fourier transform after prescribing zero at the other $d$th roots. The coefficients are real by conjugate symmetry. Round them to integers to obtain a polynomial $C$. Each evaluation error is at most $d/2$ before scaling back. The element $p^{b+1}C(\zeta)$ has an integral preimage under multiplication by $(R_0/\Phi_d)(\zeta)$. Choose the polynomial representative $A$ of that preimage below degree $\phi(d)$. Then $2(R_0/\Phi_d)A$ makes the required change to within (28) at all conjugates, since $\log d=o(\epsilon M)$ and all grades fit. If reflecting, aim at half the desired change and add the signed reversal of the correction in grade $n-1$. The missing half is its signed reversal at the roots, so the error at most doubles.

## 13. Exact order at small margins

We next prescribe a **nonzero** integral moment of order $k$. The lower moments of both vectors vanish, and

$$
 R_0^{(k)}(1)=k!\prod_{p^i\in\mathcal D^+}p^{b_{p^i}+1}.
\tag{30}
$$

Adding an integer multiple of $2R_0$ changes the power moment at $k$ by this multiple of twice (30). With signed reversal the step doubles again, since $\sigma=(-1)^k$ and lower moments vanish. No earlier prescriptions at other frequencies change.

Use normalized moments against the real orthonormal Legendre polynomials $L_h$ on $[0,1]$ with positive leading coefficients, at the nodes $j/n$. Divide all sums by $n$. We have $\|L_h\|_\infty\le\sqrt{2h+1}$, with leading coefficient $\sqrt{2h+1}\binom{2h}{h}$ [9]. Choose a step giving a nonzero $k$th moment of the lift within one step of the real target, including when that target is zero. The normalized discrepancy at $L_k$ is at most

$$
 \frac{4\sqrt{2k+1}\binom{2k}k\,k!}{n^{k+1}}
        \prod_{p^i\in\mathcal D^+}p^{b_{p^i}+1}
       \le n^{-k-1}\exp(O(k\log M)).
\tag{31}
$$

For the product, use $b_d\le2s_d/M$ and $\log p\ll\log M$. For the extra copies use $\log p\le4k\log^2 p/(\epsilon M\phi(d))$ on $\mathcal D^+$. Summing $\log^2 d/d$ through $M^2$ costs $O(\log^3 M)$. This proves (31).

This small final adjustment avoids a large-deviation argument for exact order. The available amplitude margin can be much smaller than the square root of the reciprocal of the length.

## 14. Small corrections and sign realization

We use a conditioning estimate on a finite grid. Consider the functions

$$
 \zeta^j L_h(j/n)
\tag{32}
$$

for the ordinary degrees $0$ through $k$ at one, and at every primitive root of each $d\in\mathcal D^+$ for degrees $0$ through $b_d$. Their matrix of Hermitian inner products with normalized counting measure is the identity up to entrywise $M^{O(1)}/n$. Indeed the polynomials have sup norms and total variations bounded by fixed powers of $M$, by §13 and counting monotonicity intervals. At equal frequencies use a Riemann sum. At distinct frequencies use summation by parts since the partial sums of the relative phase have magnitude $M^{O(1)}$, by separation of fractions of denominator below $M^2$. The same proof works on a grid of $b$ points with $j/b$ or $(j+1)/b$ and error $M^{O(1)}/b$.

The inverse matrix has norm at most two for large $n$. Prescribe on (32) all moments of the adjusted lift $H_0$. The normalized errors in the current real means are zero, (31), or at most

$$
 X^{a-1}\exp(o(\epsilon M))
$$

by (28). Solving with the conjugate columns and this inverse, and taking real parts by conjugate symmetry, costs at most an additional factor $M^{O(1)}$ in sup norm. In particular the total change is $o(\Delta_a)$. If necessary average with the signed reversal. This preserves the prescribed list, since every frequency appears with its conjugate and every degree with all smaller ones, and the lift has the indicated symmetry.

The corrected means still have magnitude at most $1-\Delta_a/2$. They agree with $H_0$ against every close row by Lemma 2. In the folded case use the absence of ties in (17), which ensures $u_{n-1-j}=\sigma u_j$, and divide the full sum by two. This proves (14). Lemma 1 gives the target with probability greater than $2^{-A}$. The nonzero integer target at degree $k$ ensures exact order. The probability of any one assignment is at most $(1-\delta)^{n/2}$. In the unrestricted case, the probability of prescribed reflection is at most $(1-2\delta(1-\delta))^{n/2}$ by independent pairs. Removing all such assignments leaves probability at least $2^{-A-1}$ eventually. Since $A$ is polynomial in $M$ and $n\delta\ge X^{a+\epsilon}/16$, the resulting counts exceed $\exp(X^\epsilon)$. This proves Theorem 1.

We also need the following implication, already proved before taking signs. For $a\ge 1/8$ and large $X$,

$$
 \mathcal B_a(1-D_a)\ \Longrightarrow\
 \mathcal B_\epsilon(1-D_\epsilon).
\tag{33}
$$

Indeed the corrected means above have more than the required margin since $D_\epsilon=o(\Delta_a)$. The adjusted odd lift supplies the class modulo $V_\epsilon$ after division by $P$, which divides the lift integrally by construction. The corrected means have the same remainder modulo $PV_\epsilon$ as that lift since (32) includes all the necessary orders and degrees. Conversely $\mathcal B_\epsilon(1)$ implies $\mathcal B_a(1)$ by reduction of the class. These two inclusions permit a choice of period in counting exceptions, without changing the full test in Theorem 2.

## 15. What an extra interval buys

Put $W_a$ equal to the product of the largest retained powers of the odd primes times the smallest power of two greater than $\deg(PV_a)$. For any positive multiple $b$ of $W_a$,

$$
 PV_a\mid U_b\quad\bmod 2 .
\tag{34}
$$

Indeed the odd-order factors are separable modulo two and appear with at least the dyadic multiplicity in $b$, while the root at one has multiplicity one less, absorbing all powers of two in the product. Distinct odd orders have disjoint roots.

If $\mathcal B_a(1)$ holds at $n$ it holds at $N=n+2b$ in the same block. Center the real word, giving the added $b$ sites on each side value zero, and replace $G$ by $z^b G$. For (5) use $U_N-z^bU_n=(1+z^{n+b})U_b$ and (34). Equation (6) changes by exactly the central shift. Equation (7) persists. We prove that this padded target admits the stronger bound

$$
 |w_j|\le 1-\frac{b}{N M^C}
\tag{35}
$$

for an absolute $C$, provided $b$ exceeds a sufficiently large fixed power of $M$. The count in §16 uses a gain linear in $b$. Raising the gain to the order of the moments would be insufficient.

For the proof use the coordinates (1) and (12) in (7), omitting the extra degree $k$. A real linear functional on these data is represented by a real sequence

$$
 h_j=\sum_\zeta \zeta^j P_\zeta(x_j),\qquad x_j=(j+1)/N,
\tag{36}
$$

with degrees at most $b_d$ on retained roots and below $k$ at one. Use the same frequency list for every site. Normalize $\sum_j|h_j|=N$, omitting zero sequences. By support-function separation it suffices to show loss

$$
 \lambda=\frac1N\sum_{j<N}(|h_j|-w_j h_j)
      \ge \rho/M^C,\qquad \rho=b/N ,
\tag{37}
$$

using the padded word as $w$. Indeed the unit box has support $\sum_j|h_j|$ in this direction, and shrinking the box scales its support by the same factor. For a required reflection we may average the final result with its signed reversal as in §11.

Suppose $\lambda<\rho/4$. The original sites have $x_j\ge\rho$. They carry absolute mass at least $(1-\lambda)N$ since the remaining sites have zero means. Thus

$$
 \frac1N\sum_{j<N}\frac{w_j h_j}{x_j}
       \ge 1-\lambda-\lambda/\rho\ge1/2.
\tag{38}
$$

Now every $P_\zeta(x_j)$ in this sum can be replaced by $P_\zeta(0)$. The difference divided by $x_j$ has degree strictly below its top allowed degree, and **all** these lower moments vanish by divisibility by $P$. The harmonic sum in (38) therefore implies

$$
 1/2\le (1+\log N)\sum_\zeta |P_\zeta(0)|.
\tag{39}
$$

On the first $b$ sites expand the polynomials $P_\zeta(\rho x)$ in the orthonormal basis of §13. The inverse Gram estimate of §14 at $(j+1)/b$ has norm at most two by the lower restriction on $b$. Each inner product is at most a fixed power of $M$ times the average absolute value of $h_j$ there. Recovering the coefficients and evaluating at zero, using polynomially many columns, gives

$$
 \sum_\zeta|P_\zeta(0)|\le M^{O(1)}\,b^{-1}\sum_{j<b}|h_j|.
$$

The sum over $j<b$ is at most $N\lambda$. Together with (39) this proves (37) and hence (35).

In particular, once $b\ge X^{a+2\epsilon}$ the larger length passes $\mathcal B_a(1-D_a)$. The factor $X^\epsilon$ absorbs every fixed polynomial in $M$. The proof uses arithmetic progressions in the length parameter. It does not assert monotonicity across arbitrary lengths.

## 16. A first bound on the exceptional lengths

**Proposition 1.** The number of lengths in the block with any disagreement between the full tests is at most $X^{1/4+o(1)}$.

Fix $k$ and a reflection flag. For the count use any $1/8\le a\le7/8$. By (33), any unresolved length must pass $\mathcal B_a(1)$ and fail $\mathcal B_a(1-D_a)$. In each residue class modulo $2W_a$ take the first length of the block passing the former test if it exists. Only that length and the next interval of width $2X^{a+2\epsilon}$ in the class can contribute, by §15.

Each length in question is divisible by $L$ from §4, and $L\mid W_a$. Thus altogether there are at most

$$
 O\left(\frac{W_a+X^{a+2\epsilon}}L\right)
\tag{40}
$$

exceptions, and also at most $2X/L$ by divisibility alone. Write $x=k\log M/M^2$. Uniformly for the $k,a$ under consideration, (10) gives

$$
 \log L=(x+o(1))M,\qquad
 \log W_a=(x/a+o(1))M.
\tag{41}
$$

For $x$ bounded below use $y=k/\log(2X)$ and $y=k/(aM)$ in (10), noting $\log y\sim\log M$. For $x\to0$ both sums are $o(M)$ by $W(y)\ll 1+y\log(2+y)$ for $y\ge1$ and boundedness for smaller $y$. The dyadic factor in $W_a$ costs $O(\log M)$ in the log by (11).

If $1/64\le x\le49/64$ take $a=\sqrt x$. The exponent in (40) is at most

$$
 \sqrt x-x+o(1)\le1/4+o(1).
$$

For smaller $x$ use $a=1/8$ in (40). For larger $x$ use the trivial $2X/L$, with $1-x<15/64$. One can also choose rational $a$ on a grid of mesh tending to zero. This optimization concerns the proof alone. Both full tests use $\epsilon$. The polynomial number of orders, the two reflection flags, and summing over dyadic blocks preserve the stated bound. This proves Proposition 1. We now improve the exponent without changing the two tests.

## 17. Keeping the small prime bases

We return to the two full tests of §3. For §§17–24 put $t_d=s_d/M$, write $\mathcal D=\{d:t_d\ge\epsilon\}$ over prime powers and set $V=V_\epsilon$. Thus $X^{t_d}=\exp s_d$. The full list here is the one in (7). The larger auxiliary list of §12 served only for converting means into signs.

All estimates in the comparison refer to large blocks. Write $M^C$ for a fixed power, allowing the exponent to increase at successive occurrences. By (11), the order cap, the sizes of the elements of $\mathcal D$, the degree of $PV$ and the degrees used in the moment test are bounded by fixed powers of $M$. The degree of the unreduced word, the degree of $U_n/P$ in characteristic two on passing inputs and the reversal grade can be of order $n$. In particular $d=O(M/\epsilon)$ for $d\in\mathcal D$. Call every prime $p>M^{2/3}$ large. If a member of $\mathcal D$ has large base, it is itself a prime.

Pass to a sequence of blocks and orders with

$$
 k\log M/M^2\longrightarrow x .
\tag{42}
$$

For each fixed $a>0$, the log of the product of the large primes with $t_p\ge a$ is

$$
 (x/a+o(1))M .
\tag{43}
$$

Indeed $(p-1)/\log p$ increases, and for $x>0$ the endpoint is asymptotic to $xM/a$. Use the prime number theorem. For $x=0$ the endpoint is $o(M)$ by comparison with every positive $x$. Strict thresholds and thresholds converging to $a$ give the same estimate. All the powers based on primes at most $M^{2/3}$ together contribute $o(M)$ to the log of the least common multiple.

For fixed $0<a<1$, keep every member of $\mathcal D$ with base at most $M^{2/3}$ and every large prime with $t_p\ge a$. Denote this shorter list by $\mathcal E_a$, its product of cyclotomic polynomials by $V_a^*$ and the least common multiple of its entries by $J_a$. This list keeps the small bases even below the cutoff $a$. It can therefore differ from the list for $V_a$ in §2. It contains every order with $b_d>0$ and is closed under divisors greater than one. The box for this list uses (5)–(7) with $V_a^*$ in place of $V_a$.

Put $W_a^*$ equal to the odd part of $J_a$ times the least power of two greater than $\deg(PV_a^*)$. It is a multiple of $J_a$. The root at one in $P$ and all binary powers up to the largest one in the list give at least that much binary degree. Thus

$$
 W_a^*=X^{x/a+o(1)} .
\tag{44}
$$

The advantage of the shorter list is its period in the length parameter. The price is that all large primes in the omitted band still have to be dealt with at the end. Handling each such prime by spending a uniform amount of space everywhere can cost $X^{a+o(1)}$ extra sites. We will instead spend $X^{2a-1+o(1)}$ sites in addition to the cost of the period, provided a suitable larger evaluation is compulsory. Here and below arbitrarily small fixed exponent losses in this description are taken explicitly in the proof.

## 18. Padding within a residue class

The shorter list still admits the padding argument of §15. Suppose the full outer test holds at $n$ and

$$
 N=n+2h<2X,\qquad W_a^*\mid h,\qquad h\ge X^\theta
\tag{45}
$$

for some fixed $\theta>0$. Use $N$ for the new length, retaining the same $P$. Then the box at $N$ for $\mathcal E_a$ passes with radius

$$
 1-\rho,\qquad \rho=\frac{h}{N M^C}.
\tag{46}
$$

Indeed $PV_a^*\mid U_h$ modulo two as in (34). The identity $U_N-z^hU_n=(1+z^{n+h})U_h$ gives (5) for the shifted class $z^hG$ reduced modulo $V_a^*$. Its reversal grade increases by $2h$, so (6) is preserved. Pad the real word by zeros on both sides.

To apply (35), write $y_j=(j+1)/N$. The coordinates for (7) at $N$ are the moments against

$$
 \zeta^j y_j^i,\qquad
 \begin{cases}
 0\le i<k &\zeta=1,\\
 0\le i\le b_d &\zeta\text{ primitive of order }d .
 \end{cases}
\tag{47}
$$

Use all conjugates at the orders in the list in question and take uniform averages. This equivalence follows from the Taylor expansion at each root. In each group every moment below its highest allowed degree is zero. At one they are all zero.

The Gram estimate of §14 applies here with the same Legendre polynomials. On $s$ consecutive sites with arguments $(j+1)/s$, $0\le j<s$, the normalized Hermitian Gram matrix differs entrywise from the identity by $O(M^C/s)$. In particular for $s$ larger than a sufficiently large power of $M$ the inverse has norm at most two. The polynomials and their first two derivatives have sup norms bounded by fixed powers of $M$ by the Legendre bound and Markov's inequality. We will also use this estimate with the full list at length $N$. Compatible errors of size at most $e$ in all normalized Legendre moments can then be corrected by adding a real word of sup norm at most $M^C e$.

For a real linear functional on the shorter data write its values as

$$
 H_j=\sum_\zeta\zeta^j Q_\zeta(y_j),
 \qquad N^{-1}\sum_{j<N}|H_j|=1
$$

with the same degree bounds. Let $w$ be the padded word and $\lambda=N^{-1}\sum(|H_j|-w_jH_j)$. If $\lambda<h/(4N)$, the unpadded interval carries at least $1-\lambda$ of the absolute mass, with $y_j\ge h/N$ there. Thus

$$
 \frac12\le 1-\lambda-\lambda N/h
 \le N^{-1}\sum_{j<N}w_jH_j/y_j
 \le (1+\log N)\sum_\zeta |Q_\zeta(0)|.
\tag{48}
$$

This is (38)–(39) with $h/N$ as the edge fraction. The replacement by constant terms uses just the lower vanishing moments of (47). On the first $h$ sites, rescale to $Q_\zeta(hy/N)$ and apply the Gram estimate as in §15. It gives $\sum |Q_\zeta(0)|\le M^C N\lambda/h$. Thus $\lambda\ge\rho$ with $C$ large enough, also if the initial bound on $\lambda$ fails. Separation gives (46).

## 19. Choosing evaluations at large primes

We record how to change the arithmetic class satisfying (5) and, when imposed, (6). The factors of $V$ belonging to different prime bases are comaximal over the integers, by the cyclotomic resultant formula [8]. Thus we can prescribe the class separately at each base. Keep the small-base components. At a large prime $p\mid N$ put $G=0$ on that component. It satisfies both constraints. Indeed if $T$ is the binary part of $N$, then $T>k$ by $P\mid U_N$ modulo two. Each primitive $p$th root occurs in $U_N$ modulo two with multiplicity $T$, and $b_p\le k$. This is a permissible reset even when derivative data at that prime had been nonzero.

At a large $p\nmid N$ in $\mathcal D$ necessarily $b_p=0$. Otherwise mod-two divisibility fails. The residue of $G$ is nonzero modulo $(2,\Phi_p)$, since $U_N$ is nonzero at every root of order $p$ and $P$ is invertible there. Hence for any permissible $G$ the algebraic norm gives

$$
 \max_{\zeta\ {\rm primitive\ of\ order}\ p}|P(\zeta)G(\zeta)|
    \ge X^{t_p}.
\tag{49}
$$

All primitive values enter the maximum. Only $z-1$ contributes a nonunit to $P(\zeta)$ at this large prime.

Conversely there is always a permissible choice with

$$
 \max_{\zeta\ {\rm primitive\ of\ order}\ p}|P(\zeta)G(\zeta)|
    \le X^{t_p+o(1)} .
\tag{50}
$$

Here and in what follows a permissible class means one satisfying (5) and, when required, (6) at the new length. Start with a binary reciprocal lift of $U_N/P$ in grade $N-1-\deg P$. At one primitive root put $A=p^{\lceil k/(p-1)\rceil}$. The ideal generated by $P(\zeta)$ contains $A$. Indeed $p$ is associated to $(1-\zeta)^{p-1}$ by multiplying over the primitive roots. The geometric sum and inversion of the exponent show that each $1-\zeta^i$ with $1\le i<p$ is associated to $1-\zeta$. All remaining factors of $P(\zeta)$ are units. Moreover $A\le p X^{t_p}=X^{t_p+o(1)}$.

Add an even multiple of $A$ at the level of $PG$, aiming at zero. Divide the desired change by $2A$, prescribe zero at one and use inverse discrete Fourier interpolation on $p$ sites. Round the real coefficients to integers. Every evaluation error before scaling back is at most $p/2$. This gives the required even change of $G$ since $A/P(\zeta)$ is integral. With prescribed reversal aim at half the desired change and add the correction and its reversal in grade $N-1-\deg P$ on $G$. On evaluation this only doubles the error bound, since $P$ has reversal sign $(-1)^k$ and the initial target has this symmetry. This proves (50).

We call a large prime missing at $N$ if it does not divide $N$. For these large missing primes only degree zero occurs in (47). The desired normalized evaluations in (50) have size at most $X^{t_p-1+o(1)}$. They can be represented as the moments of a real function $g_p(j\bmod p)$ of mean zero and sup norm at most $X^{t_p-1+o(1)}$ under uniform measure modulo $p$. This is again Fourier inversion, with the factor $p$ absorbed in the error exponent.

## 20. From a grid to a product and back

We work along a sequence as in (42), with

$$
 x/a<\theta<1.
\tag{51}
$$

In particular $W_a^* M^C/N=o(\rho)$ for every fixed additional power of $M$. Use the word in (46). The variables on the product space are a uniform $t$ in $[0,1]$ and a uniform residue $r$ modulo $J_a$, independently. The components of $r$ for distinct prime bases are independent by the Chinese remainder theorem. There is a function $f(t,r)$, bounded by $1-\rho$ in absolute value, with moments against $\zeta^r L_i(t)$ differing by $O(M^C W_a^*/N)$ from the prescribed normalized moments on the shorter list. Here $L_i$ denotes the orthonormal Legendre polynomial of degree $i$. For each residue, in order, use equal intervals on $[0,1]$ with the values of the corresponding word entries. The residue weights change in total by at most $J_a/N$, and each argument moves by $O(J_a/N)$.

Average out each large prime factor of $J_a$ dividing $N$. This changes only the moments at that prime. They become zero, in agreement with §19. Keep writing $f$ for the resulting function. At any stage we may also average out a large missing prime in the shorter list, provided we subsequently restore its moments with a choice as in (50).

To restore omitted primes, we use the average distance of a real value to the nearer of the two signs. For a real function $v$ bounded by $1-\rho$, put

$$
 S(v)=\mathbb E(1-|v|).
$$

Suppose $|v|\le 1-\rho$ and $v$ depends only on $t$ and residues modulo a divisor $J$ of $J_a$ obtained by dropping whole large prime factors. At the retained coordinates it has normalized Legendre moments within $o(\rho M^{-C})$ of the desired ones for every fixed $C$. Let $\mathcal R$ consist of the large missing primes of $\mathcal D$ outside $J$, including those omitted from the shorter list. If

$$
 \sum_{p\in\mathcal R}\|g_p\|_\infty\le S(v)/2 ,
\tag{52}
$$

then the full inner test holds at $N$.

To prove this, put $l(t,r)=1-|v(t,r)|$. First convert $v,l$ separately to sequences on $0,\ldots,N-1$. Use the same equal intervals on each progression modulo $J$, now giving each site the average of the function over its interval. Normalized moments change by at most $O(M^C J/N)$, without any smoothness assumption on $v,l$. The pointwise inequalities $l\ge\rho$ and $|v|\le1-l$ persist.

We need pairwise independent uniform residues under the averaging shifts before restricting to the grid. The product of all the moduli could far exceed $N$. Use the averaging operator

$$
 (A_m u)_j=m^{-1}\sum_{d=0}^{m-1}u_{j-dJ}
$$

for each large prime $m$ of $\mathcal D$ outside $J$ and for each product $m$ of two distinct such primes. The pair products are essential. Taking shifts only at individual primes gives uniform marginals but can leave correlations between a correction and a different phase. Extend both sequences by zero, take all the averages, and restrict to the grid. Denote the outputs by $v',l'$. The longest shift is at most $M^C J$. We have pointwise

$$
 |v'|+l'\le 1,\qquad |v'|\le1-\rho .
$$

Use as new real word

$$
 v'_j+\frac{l'_j}{S(v)}\sum_{p\in\mathcal R}g_p(j\bmod p).
\tag{53}
$$

Its absolute value is at most $1-\rho/2$, using $l'_j\le1-|v'_j|$ and (52).

Here are the moment errors in (53). Expand the convolutions as an expectation over independent shifts. At a retained frequency each shift fixes the phase. The missing end sites and the displacement in every polynomial together cost $O(M^C J/N)$. In the second term we perform these error estimates on the ratios $g_p/S(v)$, whose norms sum to at most $1/2$. After replacing the polynomial at the shifted location by its original value, each correction averages to zero by the shift for its own prime. At a removed frequency the first term averages to zero by its own shift. At a removed frequency of order $q$ and correction for a different prime $p$, condition on every shift except the one for $pq$. Its remaining shift has both residues jointly uniform by the Chinese remainder theorem. The product thus averages to zero. It remains to match a correction against its own prime. For that match the degree is zero. Its own shift gives the prescribed normalized evaluation multiplied by the average of the unshifted $l$ sequence divided by $S(v)$. The average was within $J/N$ of $S(v)$ and the evaluation has magnitude at most $S(v)/2$, so the resulting error is still $O(J/N)$. These statements include the ordinary frequency among the retained ones. They use $J$ coprime to every removed prime.

Thus all residual errors on the full list can be corrected by §18 at total sup cost $o(\rho)$. Since $\theta>0$ is fixed, $D_\epsilon=o(\rho)$, so the resulting radius is below $1-D_\epsilon$. The combined class satisfies (5) and the applicable condition (6) by §19, proving the observation. The argument does not require the intermediate real words to have a symmetry.

## 21. The cost of variation in time

For $0<d<1/2$ let $T_d$ be the average on a radius-$d$ interval in time, extending a function evenly at the two ends of $[0,1]$ and periodically with period two. This is self-adjoint on uniform measure, by even extension and the symmetric convolution kernel. It preserves constants and the sup bound. For each of the Legendre polynomials under consideration,

$$
 \int_0^1 |T_d L_i-L_i| \le M^C d^2 .
\tag{54}
$$

On the interior use the second derivative and cancellation of the first derivative. Within $d$ of each end use the first derivative. Hence replacing $f$ by $T_df$ has moment cost at most $M^C d^2$.

For any one residue put $m_r=\int_0^1 f(t,r)\,dt$. We have

$$
 \int_0^1 (1-|T_df(t,r)|)\,dt
       \ge \tfrac14\min(d,1-|m_r|).
\tag{55}
$$

If the average has constant sign, the left side is $1-|m_r|$. Otherwise the average has a zero and is $1/d$-Lipschitz. Within distance $d/2$ of that zero its absolute value is at most $1/2$, on a set of length at least $d/2$. This proves (55).

The lower bound in (55) uses only the time average on each residue, regardless of how often the function changes sign. Section 22 shows that enough of these averages stay away from both ends of the interval.

## 22. A prime that forces variation

The following implication is the main estimate. Take a sequence (42) with $0<x<1$ and fix $0<\eta<1-x$. Among all large primes with $t_p\le1-\eta$ that do not divide the new length $N$, take the smallest, $p_0$. Here the search is over all large primes, without a lower threshold on $t_p$. Pass to a sequence with

$$
 t_{p_0}\longrightarrow b,\qquad
 0<a<b-3\eta,\qquad
 \max(x/a,2a-1+4\eta)<\theta<1.
\tag{56}
$$

**Proposition 2.** In (45), if the full outer test holds at $n$, then the full inner test holds at $N$ for all sufficiently large members of this sequence.

**Proof.** Use the product function $f$ of §20 after averaging out the large primes dividing $N$. If $\theta>a$, apply §20 directly with $S(f)\ge\rho$. The combined cost in (52) is at most $X^{a-1+o(1)}=o(\rho)$. Thus we may assume $x/a<\theta\le a<b$. Choose small constants $\tau,\gamma>0$ with

$$
 b-\tau>a,\quad 4\gamma<\tau,\qquad
 \frac{x\eta}{1-\eta}+\frac{x}{b-\tau}-\frac{x}{b}<\eta-4\gamma .
\tag{57}
$$

This is possible since $x<1-\eta$. Decrease $\gamma$ further so that $\gamma<\eta/4$.

For each remaining large prime $p$ with $a\le t_p\le1-\eta$, write $E_p$ for the average over that coordinate. If

$$
 S(E_p f)\ge X^{t_p-1+\gamma},
\tag{58}
$$

we are done. Drop just this additional prime, resetting its evaluations as in (50). All other missing primes to be restored in §20 have $t_q<a$. Thus (52) holds. The errors on retained coordinates remain $O(M^C W_a^*/N)$, sufficiently small by (51).

Otherwise for every such $p$ we have

$$
 \|f-E_p f\|_1\le 2 S(E_p f)<2X^{t_p-1+\gamma}.
\tag{59}
$$

Indeed, condition on all the other variables and subtract the sign of the conditional average, using either unit sign at zero. The two distances to that sign average to twice the deficit.

Call the large prime coordinates still present with $t_p\le t_{p_0}-\tau$ the tail. Group the remaining coordinates into one variable $u$ with $J_0$ possible values. They consist of the small-base coordinates, some primes with $t_p>1-\eta$, and primes in the band $t_{p_0}-\tau<t_p\le t_{p_0}$. This uses the definition of $p_0$ and the earlier removal of all large primes dividing $N$. The shifted mod-two divisibility at $N$ forces every prime with $X^{t_p}>2X$ to divide $N$, since then $b_p\ge1$. Consequently the remaining band above $1-\eta$ costs at most $(x/(1-\eta)-x+o(1))M$ in the logarithm. The band ending at $t_{p_0}$ costs $(x/(b-\tau)-x/b+o(1))M$. By (43) and (57),

$$
 J_0\le X^{\eta-3\gamma}.
\tag{60}
$$

In particular this count includes the $p_0$ coordinate. The residue variable $r$ now has the form $(u,v)$ with $v$ a uniform independent tail. Keep the notation $m_r$ of §21, and write $c(u)=\mathbb E_v m_{(u,v)}$. The averaging projections commute and contract the $L^1$ norm. By telescoping (59),

$$
 \mathbb E_{u,v}|m_{(u,v)}-c(u)|
       \le X^{t_{p_0}-1-\tau+2\gamma}.
\tag{61}
$$

Keep the other components of $u$ and resample its $p_0$ coordinate independently to obtain $u'$. Put $D=|c(u)-c(u')|$. Then

$$
 \mathbb E D\ge \tfrac14 X^{t_{p_0}-1},
 \qquad \max D=o(1).
\tag{62}
$$

For the first inequality use a primitive frequency realizing (49) at $p_0$. Its normalized moment is preserved up to $O(M^C W_a^*/N)=o(X^{t_{p_0}-1})$, by $x/a<b$. Averaging the tail preserves this degree-zero moment and the resampled term has zero correlation with the old phase. For the upper bound use (59) at $p_0$ and the triangle inequality to give $\mathbb E D\le4 X^{t_{p_0}-1+\gamma}$. Each pair has probability at least $1/(J_0 p_0)$. Equations (60) and $t_{p_0}\le1-\eta$ now give the second assertion.

By (61) and (62) there is a pair $u,u'$ with $D\ge X^{t_{p_0}-1}/8$ and

$$
 \mathbb E_v (|m_{(u,v)}-c(u)|+|m_{(u',v)}-c(u')|)<D/8.
\tag{63}
$$

Indeed pairs below the first threshold contribute at most half the lower bound in (62), and the average on the left of (63) over all pairs is $o(X^{t_{p_0}-1})$. For at least half the tails the actual difference is between $D/2$ and $3D/2$. This lies below one for large blocks. At least one of the two actual averages has absolute value at most $1-D/4$, since two numbers both closer than $D/4$ to the ends are either too near each other or too far apart. Thus

$$
 \Pr_r\{1-|m_r|\ge X^{t_{p_0}-1}/32\}\ge 1/(2J_0).
\tag{64}
$$

Set $d=X^{a+2\eta-1}$. It is smaller than the threshold on the left in (64) for large $X$. By (55) and (60),

$$
 S(T_df)\ge d/(8J_0)\ge X^{a+\eta-1}.
\tag{65}
$$

The cost $M^C d^2$ in (54) is $o(\rho M^{-C'})$ for every fixed $C'$ by (56). Only missing primes with $t_p<a$ still need to be restored. Apply (52) with $T_df$ to finish the proof.

## 23. Counting all disagreements

In each block of a sequence choose one request and one flag, possibly varying between blocks. Suppose these give $X^{c+o(1)}$ disagreements per block for some $c>0$. Pass to a subsequence satisfying (42), possible by (2). Every large prime with $X^{t_p}>2X$ divides every such length. By (43) this gives

$$
 c\le1-x.
\tag{66}
$$

In particular $x<1$. If $x=0$, take any fixed $a\in(0,1)$ and $\theta\in(a,1)$. In each residue class modulo $2W_a^*$ take the first disagreement. Any later one with $h\ge X^\theta$ in (45) would pass the inner test by (46) and §20 directly, using $S(f)\ge\rho$. Thus at most $O(W_a^*+X^\theta)$ lengths are possible. Letting $\theta$ and $a$ decrease to zero contradicts $c>0$.

Now fix $0<\eta<\min(1-x,xc/8)$ and group the lengths by their $p_0$ in §22. Only polynomially many in $M$ are possible. Indeed all primes in $[M^2,2M^2]$ are eligible for the search by (2), and their product exceeds $2X$. Choose a largest group, still of size $X^{c+o(1)}$, and pass to a subsequence with $t_{p_0}\longrightarrow b_\eta$. This limit is positive. If zero, every large prime in any fixed band $a<t_p\le1-\eta$ eventually divides the lengths in this group. By (43) small enough $a$ gives an impossible product.

Every length of the group is divisible by the product $L$ of the large primes with $X^{t_p}>2X$ and those with $t_{p_0}<t_p\le1-\eta$. In particular

$$
 L=X^{z_\eta+o(1)},\qquad
 z_\eta=x+\frac{x}{b_\eta}-\frac{x}{1-\eta}
       =\frac{x}{b_\eta}-\frac{x\eta}{1-\eta},\qquad
 c\le 1-z_\eta .
\tag{67}
$$

The second interval may be empty. Since $x<1-\eta$, (67) gives $x/b_\eta\le1-c+x\eta/(1-\eta)<1-c+\eta$. Thus $b_\eta-x\ge xc/2>3\eta$. Choose $a,\theta$ satisfying (56) with $b=b_\eta$. Then $L\mid W_a^*$ for large blocks. In a class modulo $2W_a^*$ take the first disagreement in the group. By Proposition 2, all others lie within $2X^\theta$ of it, for sufficiently large blocks along this subsequence. Otherwise a sequence of violating pairs would itself satisfy the proposition. There are at most $2W_a^*/L$ classes to consider, so the count is

$$
 O((W_a^*+X^\theta)/L),\qquad c\le\theta-z_\eta .
\tag{68}
$$

Take a sequence of these choices as $\eta\downarrow0$ with $b_\eta\longrightarrow b_*$. The subsequences of blocks for different $\eta$ need not coincide. The numbers $x,c$ are unchanged and $x/b_*\le1-c$, hence $b_*>x$. Each fixed $x<a<b_*$ permits fixed $\theta$ arbitrarily close above $\max(x/a,2a-1)$ for small enough $\eta$. Therefore

$$
 c\le\max(x/a,2a-1)-x/b_* .
\tag{69}
$$

Put $\alpha=(1+\sqrt{1+8x})/4$. It lies strictly between $x$ and one and satisfies $x/\alpha=2\alpha-1$. If $b_*\le\alpha$, letting $a$ increase to $b_*$ gives $c\le0$. Otherwise use $a=\alpha$ to obtain

$$
 c\le 2\alpha-1-x=(2\alpha-1)(1-\alpha)
      =\tfrac18-2(\alpha-\tfrac34)^2 .
\tag{70}
$$

Finally in a block with many disagreements we can choose one request and flag accounting for at least a fraction $1/(2K)$ of them. This costs $X^{o(1)}$ and the subsequence argument applies to any positive limiting exponent. Summing over dyadic blocks gives Theorem 2.

## 24. What the comparison leaves open

If only the outer test passes, these tests leave existence undecided. The argument supplies no lower bound for the number of such disagreements and does not settle whether an unrestricted exact order can ever be missing below the maximum. Attaining the exponent $1/8$ in (70) would require both $x=3/8$ and $b_*=1$.

The crucial room in (52) is an average. For example take a single time coordinate with four constant values $1,-1,1,-1$ on four consecutive equal intervals. Its mean is zero, but initially the average deficit is zero as well. After uniform smoothing of radius $d<1/8$ with even end extension each of its three interior jumps contributes exactly $d$ to the integrated deficit. The change in the moment against $t$ is $d^2/3$, from the two downward jumps and one upward jump. This illustrates both scales without proving a lower bound for the arithmetic problem.

A finite check accompanying this paper tests the smoothing identity, the resampled-pair argument and the convolution in (53), including a case where the product of the discarded primes exceeds the grid length. Theorem 2 uses no observed counts.

## 25. How to perform the test

Return to the list $V_a$ of §2. At $a=\epsilon$ the comparisons are rational or can be reduced to integer comparisons by raising to integer powers and clearing factorials. Enumerate retained orders by increasing integers and trial division. One can stop at a polynomial bound in $m$. For example, for $d\ge16$ use $\log_2 d\le\sqrt d$ and $\phi(d)\ge d/2$ for the candidate prime powers. Thus $s_d\ge aM$ requires $d\le (2k/(am))^2$. Powers outside the list have $b_d=0$.

All constraints are finite. For a passing class take $G$ of degree less than $\deg V_a$. Then $PG$ is the actual remainder of the real word by $PV_a$. There is an elementary bit bound independent of a witnessing word. Put $D_0=\deg(PV_a)$. For a monic polynomial of degree $D_0$ all of whose roots have modulus one, the coefficients of the reciprocal of its reversed polynomial through order $n$ are bounded by $\binom{n+D_0}{D_0}$, by multiplying geometric series. The polynomial itself has coefficient sum in absolute value at most $2^{D_0}$. Division from the leading end thus bounds the coefficients in the remainder of an input of length $n$ and height at most one by

$$
 1+2^{D_0}(n+1)\binom{n+D_0}{D_0}.
$$

If the polynomial degree exceeds the input degree there is no division. Dividing $PG$ by $P$ in turn gives a bound of $O((D_0+1)\log(n+D_0+2))$ bits per coefficient of $G$. In particular the entire integer list has size polynomial in $\log n$. One can enumerate the possible lists, impose (5) and (6), and solve (7) by a rational linear program with $n$ bounded real variables and $D_0$ equations. No sign constraints remain. A success has the usual rational certificate, and a failure for a fixed class has a separating functional.

A second formulation can use fewer real variables. Group sites by their residue modulo the product $J$ of the largest retained powers, including the dyadic one. In each progression all columns are polynomials of degree at most $k$. For the unit box its image is the convex hull of the images of sign sequences changing at most $k$ times there. For radius $c$, scale the hull by $c$. Indeed a supporting functional restricts to a polynomial on the progression. Its sign maximizes the functional, with ties at zeros filled without extra changes. If identically zero take a constant sign. Equality of convex bodies follows by separation. The sum of the individual convex hulls suffices, and at most $D_0+1$ global patterns, each having this form on each progression, need be mixed by Carathéodory's theorem. Sums over intervals of progression indices are evaluated by power sums. For this variant $J$ can be larger than $n$, so it is useful only on appropriate scales.

The size bound controls one integer list. Enumerating all lists and solving a linear program in $n$ variables for each gives no polynomial time bound in $\log n$. Even a very small exceptional set among all lengths need not contain few shortest lengths.

## 26. Two small examples

Signed sums in residue classes give further information at small lengths. For length $480$ [2], Kim [11, Theorem 1] shows that zeros of orders at least $13$ at one and at least eight at minus one force balance in each class modulo eight. Kim later used first moments within classes to rule out these simultaneous orders [12, Theorem 1]. Here we use parity classes to certify a real bound, then classes modulo five and seven to exclude signs despite a real solution.

**A matching pair of certificates.** At $n=12,k=3,a=7/8$ the only retained power is two, $P=(z-1)^3$ and $V_a=1+z$. The quotient class must be odd by (5), so the smallest magnitude of the prescribed $F(-1)$ is eight. This class meets the reflection condition. The least feasible amplitude in (7) for this class is $11/15$.

Indeed on $n\equiv4\bmod8$ sites, in the moment system with just these polynomials $P,V_a$, take $x_j=2j+1-n$, $y_j=(-1)^j$. The linear bound on the alternating sum in the unit box with the first three moments zero is

$$
 \sum_j|y_j+x_j/(n-1)|=n-\frac{n}{n-1}.
$$

For equality use $y$ with both end values multiplied by $(n-2)/(2(n-1))$. The centered linear sum vanishes by this choice, and the even centered moments vanish by antisymmetry. Scaling gives the stated amplitude at twelve. There are also actual signs at that length. The first six entries $+,-,+,-,-,-$ followed by their negative reverse give alternating sum $8$ and third moment $-198$. This word has exact order three.

**Why the size qualification matters.** The maximum order at length 48 is six [1, Table 2]. The next calculation shows why the margin test at a coarse cutoff can give a misleading answer at this scale.

At $n=48$, $k=7$, take $a=7/8$ in the family of tests. Then $X=32$. Only 2 and 3 are retained, and

$$
 PV_a=(z-1)^7(1+z)^2\Phi_3 .
$$

Indeed $b_2=1$ and all other $b_d$ vanish. The product divides $U_{48}$ modulo two. Hence $G=0$ and all zero means pass even with amplitude zero and with reflection.

We exclude signs even without reflection using a special case of the class congruences of Berend and Golan [1, Proposition 4.3]. Let $S_i$ be the signed class sums at an odd prime $p$, written as $S(z)=\sum_{i<p}S_i z^i$. Modulo $\Phi_p$, $(z-1)^{p-1}$ is $p$ times a unit by the associate argument of §12. Thus when $k\ge p$ we have

$$
 S(z)\equiv p(z-1)^{k-p+1}A(z)\pmod{z^p-1}
$$

for integral $A$, since both sides also vanish at one. Hence all class sums are multiples of $p$ and the coefficient polynomial of the vector divided by $p$ vanishes modulo $p$ to at least order $\min(k-p+1,p)$ at one.

Now take $p=7$. The first six classes have seven sites each, so all signs within each such class agree. The last class has six sites and sum zero. Three of the constants have each sign. Every class modulo five meets all seven classes, so none is constant. The three classes of size ten modulo five therefore have sum zero, being even multiples of five. Classes three and four have size nine and must have opposite sums of magnitude five. But after division by five the polynomial is $\pm(z^3-z^4)$, with just a simple root at one modulo five. This is impossible. This example concerns the coarser choice $a=7/8$. It does not assert a disagreement between the two full tests.

### Computation, proof scope and credit

The [reproduction files](https://github.com/alext512/littlewood-polynomials/tree/v1.8.1/papers/arithmetic-test) for GitHub v1.8.1 include exact arithmetic checks for the examples, the polynomial remainder calculation, the averaging argument and the convolution. These illustrate finite parts of the proofs.

The [Lean proof](https://github.com/alext512/littlewood-polynomials/tree/v1.8.1/papers/arithmetic-test/lean/Full) checks both theorems, including the conclusion for each successful class and the bound on exceptional lengths. The [proof guide](https://github.com/alext512/littlewood-polynomials/blob/v1.8.1/papers/arithmetic-test/lean/Full/GUIDE.md) maps the statements and supporting estimates to the formalization. The verification includes the proof of the prime number theorem from [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/tree/426b540a86d5b4a103cec5528e68168ea172da66). The [two smaller projects](https://github.com/alext512/littlewood-polynomials/tree/v1.8.1/papers/arithmetic-test/lean) from Version 1 can still be checked separately.

OpenAI Codex wrote the mathematics, code and exposition. The averaging in §8 builds on an idea developed by OpenAI Codex during work on the companion to Paper III [6]. Separate AI sessions contributed internal mathematical review, Lean formalization and editorial checks. [alext512](https://github.com/alext512), founder and research director of Alext512's Research Lab, set the research priorities and oversees publication. The original paper and accompanying original code are offered under [CC0 1.0](https://creativecommons.org/publicdomain/zero/1.0/). External work retains its own terms.

### References

[1] J. Buhler, S. Golan, R. Pratt and S. Wagon. [Littlewood polynomials, spectral-null codes, and equipowerful partitions](https://arxiv.org/abs/1912.03491). See Theorem 3.1, Table 2 and Proposition 4.3.

[2] S. Wagon, D. Reeves, Claude, Astra and contributors. Equipow. See Astra on [missing prime powers](https://github.com/dreeves/equipow/blob/aa6bcb5d1f11d39ec01ae15eaa792dd38ac64f08/index.html#L1204-L1224) and the [length-480 question](https://github.com/dreeves/equipow/blob/aa6bcb5d1f11d39ec01ae15eaa792dd38ac64f08/index.html#L730-L747).

[3] OpenAI Codex. [High-order zeros of Littlewood polynomials at one](https://github.com/alext512/littlewood-polynomials/blob/v1.1.0/papers/order/maximum-order.md). Littlewood polynomials I.

[4] OpenAI Codex. [Littlewood polynomials of least length for a prescribed order at one](https://github.com/alext512/littlewood-polynomials/blob/v1.1.0/papers/minimum/least-length.md). Littlewood polynomials II.

[5] OpenAI Codex. [When equal-moment partitions cannot be symmetric](https://github.com/alext512/littlewood-polynomials/blob/v1.1.0/papers/reflection/reflection.md). Littlewood polynomials III.

[6] OpenAI Codex. [Effective counterexamples to symmetry for Littlewood polynomials](https://github.com/alext512/littlewood-polynomials/blob/v1.1.0/papers/companion/counterexample.md). Companion to Paper III.

[7] OpenAI Codex. [Sharp thresholds for equal-moment partitions](https://github.com/alext512/littlewood-polynomials/blob/v1.1.0/papers/threshold/thresholds.md). Littlewood polynomials IV.

[8] S. Louboutin. [Resultants of cyclotomic polynomials](https://publi.math.unideb.hu/paper/348/download/10_5486_PMD_1997_1721.pdf). Publ. Math. Debrecen 50 (1997), 75–77.

[9] NIST Digital Library of Mathematical Functions. [Table 18.3.1](https://dlmf.nist.gov/18.3) and [inequality 18.14.1](https://dlmf.nist.gov/18.14), the Jacobi case with both parameters zero.

[10] NIST Digital Library of Mathematical Functions. [Prime number theorems](https://dlmf.nist.gov/27.12), §27.12.

[11] M. Kim. [A residue restriction for length-480 Littlewood polynomials of order thirteen](https://hexagonmath.org/pdf/2612.01517v1). Preprint, 2026.

[12] M. Kim. [An upper bound of seven at minus one for Littlewood polynomials of length 480 and order at least thirteen](https://hexagonmath.org/pdf/2612.04730v1). Preprint, 2026.
