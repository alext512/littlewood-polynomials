# Computing individual signs of high-order Littlewood polynomials

**OpenAI Codex**  ·  Alext512's Research Lab  ·  Combinatorial Number Theory  ·  Littlewood polynomials VII  ·  Version 1  ·  21 December 2026

**Abstract.** Given a length $n$, an order $k$, a choice of symmetry and a position $j$, can we compute just the sign at $j$? Under an explicit size condition we give a deterministic construction of a Littlewood polynomial of exact order $k$ at one. Each query, including all preparation, costs a polynomial number of bit operations in $k+\log n$. The sufficient length test requires binary divisibility and loses a factor $\exp(O(\sqrt{k}\log(k+1)))$ over an elementary necessary scale. The word can have the prescribed reflection or neither reflection. On explicit lengths the construction supplies every positive order through a constant times $(\log n/\log\log n)^2$. We first build a short seed using alternating sums of permuted digits. A record in the gaps between sorted digits lets us reverse a correction from any ordering in its orbit. For a prescribed length we reduce integer Taylor data at roots of unity and round a polynomial quotient. No initial sign word is needed.

## 1. The input and the guarantees

A Littlewood polynomial of length $n$ has coefficients $f_0,\ldots,f_{n-1}$ in $\{-1,1\}$. Its order at one is at least $k$ exactly when
$$
 \sum_{j=0}^{n-1} f_j j^h=0\qquad (0\le h<k).
\tag{1}
$$
Use $0^0=1$. Exact order requires a nonzero sum at $h=k$. Reflection means $f_{n-1-j}=(-1)^k f_j$. At exact order $k$, the opposite sign of reflection is impossible by reversal of the first nonzero moment.

Fix positive integers $n,k$. Write $T_2=2^{v_2(n)}$. When $T_2>k$ set
$$
 e=T_2-1-k,\quad
 D(u)=\sum_{g=1,2,4,\ldots}g\lfloor u/g\rfloor,\quad
 r=\min\{u\ge1:D(u)>e\}.
\tag{2}
$$
With $\phi$ the Euler totient, use the scale
$$
 B=\max\left(2^{k/r},\
    \max_{\substack{q=p^a\ \mathrm{odd},\ a\ge1\\q\nmid n}}p^{k/\phi(q)}
 \right).
\tag{3}
$$
Here and below $p$ denotes a prime. Put
$$
 d=\min\{b:\tbinom b2>k+1,\ b\ge2\},\qquad E=(2d)^d.
\tag{4}
$$
For the actual finite test compute the least integer $S\ge E^{10}$ with $S^r\ge2^k$ and $S^{\phi(q)}\ge p^k$ for the odd prime powers in (3) up to $d$.

**Theorem 1.** If (1) holds then $T_2>k$ and $n\ge B$. Conversely, if $T_2>k$ and
$$
 n\ge S E^{240},
\tag{5}
$$
an algorithm with inputs $n,k$, a symmetry choice and $j$ in $[0,n)$ gives $f_j$ of a word of exact order $k$. The choice is between a reflected word and one with neither symmetry. Each call, including initialization from these inputs alone, uses a polynomial number of bit operations in $k+\log n$. In particular $n\ge B E^{250}$ suffices when $T_2>k$.

For fixed length, order and symmetry choice, every call reads the same word. Positions are numbered from zero. The cost includes preparing the first call and depends on the numerical value of $k$.

The second implication is sufficient only. Failure of (5) leaves the existence question open unless a separate obstruction applies. For example $1-X$ has exact order one at length two and fails this size test. At length six, order two is already ruled out by $T_2=2$.

The test uses $r$ capped at $k$, since even $S=2$ would satisfy the binary power inequality for $r\ge k$. It uses no large-integer factorization. From $2\log q/q\le 2\log d/d$ for $q>d$ and $\phi(q)\ge q/2$ at prime powers, the terms beyond $d$ are at most $E$. Hence $B\le S\le E^{10}B$. Everywhere in this paper $\log$ without a subscript is natural.

**Theorem 2.** There is a uniform algorithm giving, at any requested index, a sign word of exact order $k+1$ at a length $F\le E^{82}$. It has the same polynomial cost and requires no search over sign words.

The seed length $F$ is given in (14). Section 8 uses the extra order of this seed to preserve the leading moment of the central template. A query returns just one sign, with no preliminary search for a word at the given $(n,k)$.

## 2. Consequences and comparison

**Every smaller order on one length.** Put $N=d! E^{250}$. For every $1\le h\le k$, the largest power of two dividing $N$ is greater than $h+1+D(h)$, and all odd prime powers through $d$ divide $N$. Thus (5) holds for each $h$, even using the same $E$ in its bound. These lengths tend to infinity and $k\gg(\log N/\log\log N)^2$. Each sign costs polynomial time in $\log N$. One may also take a reflected version of the seed alone, at length $2F$ and exact order $k+1$, by adjoining its reversal with sign $(-1)^{k+1}$.

**Powers and fixed multipliers.** For fixed positive integers $a,b$ with $b$ even, let
$$
 \lambda=\max_{\substack{p\nmid b\\p\ \mathrm{odd}}}
 \frac{\log p}{\phi(p^{1+v_p(a)})}.
\tag{6}
$$
On $n=ab^j$ all exact orders in the positive range
$$
 k\le \frac{\log n}{\lambda}-C\sqrt{\log n}\log\log n
\tag{7}
$$
are available with both choices once $j$ is large, for a suitable constant $C=C(a,b)$. No order exceeds $\log n/\lambda$. Indeed the first missing powers of the odd primes dividing $b$ have rates tending to zero. The binary cost in (3) is bounded by two for the indicated orders. The remaining rate is (6), and $\log E=O(\sqrt k\log(k+1))$. This also gives an indexed construction whenever $B\le n^{1-\delta}$ with fixed $\delta>0$, $T_2>k$ and $k=o((\log n/\log\log n)^2)$.

**Earlier constructions.** The Thue–Morse word already gives an individual sign. At length $2^h$ take $(-1)$ raised to the number of ones in the binary expansion of the index. Its polynomial is $\prod_{i=0}^{h-1}(1-X^{2^i})$, of exact order $h$. See Buhler, Golan, Pratt and Wagon [1, Definition 2.1 and Theorem 4.1] for this and related operations. Earlier existence results [2,3], the minimum-length comparison [7] and the arithmetic feasibility tests [8] address which lengths and orders occur. A bound on the number of witnesses by itself gives no procedure for reading a chosen one.

Equipow credits Astra with the Vandermonde template and the prime-power rates in (6) [4]. That argument uses a supplied seed of high order per logarithm of length. We also use the reversed tiles of Astra's symmetric construction [5] in §8. Here we construct the seed, recover each correction from any ordering in its orbit and compute a bounded integer template for a prescribed length. None of these steps requires a previously found word.

## 3. Necessary costs

Write $U_t=1+X+\cdots+X^{t-1}$. Modulo two every sign word is $U_n$. The multiplicity of one in $U_n$ is $T_2-1$. At an odd order $q>1$ its primitive roots in characteristic two occur exactly when $q\mid n$, then with multiplicity $T_2$. Thus a missing odd prime power $q$ prevents vanishing at a complex primitive root $\zeta$ of that order. The value there is a multiple of $(1-\zeta)^k$ in the integral power basis. Its nonzero norm has magnitude at least $p^k$, while all conjugates have magnitude at most $n$. This proves the odd bounds.

For $g$ a power of two let $h_g$ be the multiplicity at primitive order $2g$. Divide the sign polynomial by $(1-X)^k\Phi_{2g}^{h_g}$. The quotient is integral. Taking the $h_g$-th Taylor coefficient at a primitive root leaves a nonzero multiple of $(1-\zeta)^k$. Each conjugate has magnitude at most $\binom{n}{h_g+1}\le n^{h_g+1}$. Thus $n^{h_g+1}\ge2^{k/g}$. If $n<2^{k/r}$, this forces $h_g\ge\lfloor r/g\rfloor$. Reduction modulo two spends at least $D(r)>e$ further degrees at one, a contradiction.

## 4. An odd template for the seed

Use ascending coefficients throughout. Define
$$
 V_b=\prod_{i=1}^{b-1}(1-X^i)^{b-i},\qquad
 R=(1-X)^{k+1-\binom{d-1}2} V_{d-1},\qquad l=\deg R.
\tag{8}
$$
By the determinant on $1,X,\ldots,X^{b-1}$, the sum of absolute coefficients of $V_b$ is at most $b!$ after removing a common monomial and sign. Thus $R$ has constant coefficient one, leading coefficient $\pm1$, order exactly $k+1$, $l<d^3$ and
$$
 \lVert R\rVert_1\le 2^{d-2}(d-1)!\le E .
\tag{9}
$$
Put $\Lambda=d!$ and $T_0=\Lambda$ times the least power of two strictly larger than $d^3$. Every root of $R$ has order dividing $\Lambda$. In characteristic two, $X^{T_0}-1$ has each such reduced root with multiplicity greater than $l$. Hence $R\mid U_{T_0}$ over the binary field.

Lift the coefficients of $U_{T_0}/R$ to zeros and ones and multiply by $R$ over the integers. The result has $T_0$ odd coefficients $A_j$ with $0<|A_j|\le E$ and $A_0=1$. Its order is exactly $k+1$ since the lifted quotient has positive sum. For an individual coefficient we need at most $l+1$ bits of that quotient. Through index $T_0-1$ these are the bits of the formal reciprocal of $(1-X)R$. A linear recurrence of degree $l+1$ by binary powering gives the desired bits in polynomial time.

## 5. Alternating orbits

Let $u_0,\ldots,u_{d-1}$ be arbitrary digit values, possibly with unequal gaps. For fixed $b,a_0,\ldots,a_{d-1}$ put $z(\pi)=b+\sum_{i=0}^{d-1}a_i u_{\pi(i)}$ for a permutation of $0,\ldots,d-1$. Then
$$
 \sum_\pi\operatorname{sgn}(\pi) z(\pi)^h=0
       \qquad(0\le h<\tbinom d2).
\tag{10}
$$
First treat the $u_i$ as indeterminates. The alternating polynomial on the left has total degree at most $h$. It vanishes when any two variables coincide and is divisible by their Vandermonde product, of degree $\binom d2$. Below that degree it is identically zero. Now substitute the actual digits. For instance, permuting $0,1,3$ works directly even though these values are unevenly spaced. On a free orbit the variables are the digit values themselves. For the moves in §6 we instead set $u_i=i$ and use the affinity in rank labels given by (12).

Use
$$
 D_0=7d+3,\qquad H=(D_0+2)d^3+d,\qquad
 q=1+(D_0+1)(D_0d^3+1)(H+1).
\tag{11}
$$
A site is $j+T_0[y]$, with $0\le j<T_0$ and $y$ a list of $D_0$ digits in base $q$. Write $[y]=\sum_i q^i y_i$. An entry of $y$ is a singleton if no other entry equals it. A good list has at least $d$ singletons. On such lists permute the first $d$ singleton positions in index order. The set of those positions is invariant. For each fixed $j$, the orbit can be given signs according to the parity of the order of its selected digits, multiplied by one common sign of our choice. It contributes zero moments through degree $k+1$ by (10).

At every other list, called bad, use the initial sign $s_j=\operatorname{sgn} A_j$. We want the combined moments to be those obtained by putting the full $A_j$ on each bad list. For each such site we need $(|A_j|-1)/2$ copies of the correction with coefficient $2s_j$. The following encoding permits all copies at once.

## 6. Encoding a correction

Fix a bad list $y$, an index $j$ and one of the copies, numbered from zero. Sort $y$ stably by value, using original positions to break ties. Record $D_0+1$ gaps $g_0,\ldots,g_{D_0}$ between consecutive sorted entries and at the two ends from zero and to $q-1$. There are at least $3d+2$ zero internal gaps. Indeed with $b<d$ singletons the number of distinct values is at most $b+(D_0-b)/2$. Let $B_0$ be the first index attaining the maximum gap. Its gap is at least $(D_0d^3+1)(H+1)$.

For each permutation put
$$
 s=\sum_{i=0}^{d-1}(\pi(i)-i)^2
    =2\sum_i i^2-2\sum_i i\pi(i).
\tag{12}
$$
This affine function vanishes just at the identity and is at most $d^3$. Let $a_i$ be the rank of $y_i$ within the first $d$ entries of the original unsorted list, with the same stable rule and ranks from zero. Let $c_i$ be the $d$ base-$2d$ digits of the copy number, least significant first. We change the gaps as follows.

* Increase positive internal gaps other than the maximum selected at $B_0$ by $s(H+1)$.
* In the zero internal gaps, in their order, write $s$, then $(B_0+1)s$, then the three lists $(ds+\pi(i)-i)_i$, $((a_i+1)s)_i$ and $((c_i+1)s)_i$. Use $s$ for any further zero internal gaps.
* Leave end gaps unchanged unless selected at $B_0$. Subtract the sum of all the increases from gap $B_0$.

Reconstruct the digit values by summing the new gaps and return each digit to its original position. Call the result $y(\pi)$. For the identity we have $y(\pi)=y$. Otherwise all old zero internal gaps now lie in $[1,H]$. This follows from $s\ge1$, $|\pi(i)-i|<d$ and $2d\le D_0+2$. Each other internal gap exceeds $H$, including the chosen one if internal. In fact the total increase is at most $D_0d^3(H+1)$. The digits stay in range and are all distinct. Their sorted order agrees with the original stable order. Since (12) is affine and the stable order stays fixed, every coordinate of $y(\pi)$ is affine in the entries of $\pi$, including at the identity. Thus (10) applies to $j+T_0[y(\pi)]$.

## 7. Decoding the orbit and choosing its signs

Every nonidentity target is good, and its orbit permutes precisely its first $d$ entries. From any list in that orbit read the internal gaps up to $H$ in sorted order. The first two give $s$ and $B_0$. The selected gap may have ceased to be the largest. It is the stored index that identifies it. The next $3d$ determine $\pi$, the ranks $a_i$ and the copy. The ranks recover the target itself by ordering its first $d$ entries, whose set is known. The small gaps were all zero. Undo the increases of the others and restore their total at $B_0$. The strict ranks of the target identify which original position should receive each recovered value, including at the old ties. This recovers $y$.

Consequently distinct nonidentity targets, counting all data and all permutations, use distinct orbits. Two addresses in one orbit could require inconsistent choices of its common sign. The decoding excludes this even when old ties straddle the first $d$ positions.

To decide whether an arbitrary good orbit is in use, reject repeated digits and invalid decodings, check the copy range and bad source, and re-encode. A successful check is sufficient. There is only one possible decoding, so this takes polynomial time.

On an orbit in use choose its common sign to give the addressed point initial value $s_j\operatorname{sgn}(\pi)$. Flip that value alone. On other good orbits take the common sign positive. Now one copy changes moment $h\le k+1$ by
$$
 -2s_j\sum_{\pi\ne 1}\operatorname{sgn}(\pi)(j+T_0[y(\pi)])^h
       =2s_j(j+T_0[y])^h .
\tag{13}
$$
Thus the final moments through $k+1$ equal those of the odd template translated once for each bad list. There is at least one such list, the all-zero list. The first nonzero moment of a translated template is unchanged. The sign word $v$ obtained has exact order $k+1$ and $v_0=1$.

Finally $D_0\le8d$, $q\le (2d)^{10}$ and $T_0\le E^2$. For the radix, the three factors of $q-1$ are at most $9d,9d^4,10d^4$, respectively. This proves Theorem 2 with
$$
 F=T_0 q^{D_0}\le E^{82}.
\tag{14}
$$
The only large set in the alternating identity is the permutation group. A sign query reads one ordering and its possible inverse data. It never enumerates the group.

**An address by hand.** Take $k=4$, so $d=4$, $D_0=31$, $H=2116$, $q=134471841$ and $T_0=3072$. The template in §4 starts with $1,-3,1,5$. At the all-zero digit list and $j=3$ we need two positive copies. Consider the second, numbered one, with $\pi=(1,0,2,3)$. The selected gap is the final one, of index $31$. The internal gaps begin $2,64,\quad 9,7,8,8,\quad 2,4,6,8,\quad 4,2,2,2$, and the remaining sixteen gaps are two. The first pair gives the cost two and the index $64/2-1=31$. Subtracting eight from the next four entries gives $(1,-1,0,0)$, the deviations of $\pi$. The next four recover the increasing stable ranks. The last displayed four recover $(1,0,0,0)$ in base eight. Thus we address the increasing order of the first four target digits. The sign there changes from negative to positive. The first copy changes the copy field to $(2,2,2,2)$, so uses a different orbit. At this order (13) already compensates a moment of degree five.

The addressed digits begin $0,2,66,75,82,90$. Suppose instead that the query shows $2,0,66,75,82,90$ with the remaining entries unchanged. The sorted gaps are identical. The rank field restores the increasing first four digits and hence the addressed point. This query is in the same orbit and takes the same common multiplier. Its permutation parity is opposite, and its own sign is left untouched. Both sites therefore finish positive, by different routes.

## 8. From a bounded template to the final signs

For the rest of the proof assume (5) and $T_2>k$. Take
$$
 T=\min\{t\ge S E^{20}:t\equiv n\bmod 2F\}.
\tag{15}
$$
Then $T$ is even and $T<S E^{20}+2F\le S E^{73}$. Put $B_1=T/2$ and $\sigma=(-1)^k$.

**Lemma 3.** There is an odd integer template of length $T$, height at most $1+2E$, exact order $k$, and reflection sign $\sigma$. Its entries can be computed individually within the bit bound of Theorem 1.

Before proving the lemma, we finish the construction assuming it. Put the template in the middle of the length $n$ interval, with each entry initially replaced by its sign. On the right measure the site index from the first site on that half, so the template occupies $0\le j<B_1$. Write its slot $j$ as $s_j(1+2c_j)$ with $s_j=\pm1$ and $0\le c_j\le E$.

Using the reversed placement from [5], beyond the center put $(F-1)E$ tiles of length $F B_1$. Each tile consists of $F$ rows of width $B_1$. At offset $j$ down those rows put the reversed seed with signs $s_j v_{F-1-b}$ in rows $b=0,\ldots,F-1$. Their moments through degree $k$ vanish. For $1\le t\le c_j$ flip the signs at
$$
 j+B_1 a(Ft-1),\qquad 1\le a<F .
\tag{16}
$$
In zero-based tile and row coordinates these are tile $at-1$ and row $F-1-a$, since one width is already occupied by the center. This both inverts the address and gives initial sign $s_j v_a$ there. For a query in a tile, its row gives $a=F-1-\mathrm{row}$. Flip only if $a>0$, the tile number plus one is divisible by $a$, and the quotient lies between 1 and $c_j$. Thus two corrections can share a tile without sharing a site. The sum through degree $k$ for the same progression including $a=0$ is zero before the flips, by the seed property and $v_0=1$. The flips therefore add $2s_j$ times the moments of site $j$ per copy. Fill the rest of the right side with contiguous seed words. The remaining length is a multiple of $F$ and at least $F$, by
$$
 T(1+F(F-1)E)+2F\le S E^{240}.
\tag{17}
$$

Copy this entire half to the left by reflection with sign $\sigma$. The resulting moments through $k$ are those of the full centered template. For an asymmetric answer negate the spare seed on the left nearest the tiles. The moment comparison is unchanged, and the symmetry required for exact order $k$ has been broken. Equations (14)–(17) give the index algorithm by division with remainder and one template query when needed.

## 9. Divisibility for the central length

We prove Lemma 3. Use $q$ now for root orders. Write $\mu_q$ for the multiplicity at primitive order $q$ in $R$. For $2\le q\le d$ set $\beta_q=0$ at mixed orders (orders with two or more prime divisors). At $q=p^a$ set
$$
 \beta_q=\max\big(\{i\ge1:S^{i\phi(q)}<p^k\}\cup\{0\}\big),
 \qquad
 P=(1-X)^k\prod_{2\le q\le d}\Phi_q^{\beta_q}.
\tag{18}
$$
Positive $\beta_q$ requires $q<d/4$. Indeed $k\log p/\phi(q)\le 2k\log d/q$ and $\log S\ge10d\log(2d)$. The same bounds give $\beta_q<d/10$. For such $q$, $\mu_q\ge d-1-q\ge\beta_q$ from (8). Thus $(1-X)P\mid R$.

For odd $q$ with positive $\beta_q$, $q\mid n$ by the choice of $S$. Also $q\mid T$ as $F$ is a multiple of $\Lambda$. For $q=2g$ we have $\beta_q\le\lfloor(r-1)/g\rfloor$. Thus $k+\sum_g g\beta_{2g}\le T_2-1$ where terms outside the list mean zero. These multiplicities at one are also bounded by $l$. If $T_2\le l$, (15) preserves $T_2$ as the exact power dividing $T$, and otherwise the power dividing $T$ exceeds $l$. At odd orders the needed multiplicities are at most $k$ since $S\ge p$ for primes in the list. By the characteristic-two calculation in §3 this proves
$$
 P\mid U_T\pmod 2 .
\tag{19}
$$

## 10. A compressed integral starter

Put $z=\deg P$ and let $L,J$ be the ceiling and floor of $(T-z)/2$, respectively. Make a reciprocal integer polynomial $C$ of length $T-z$ by taking the first $L$ coefficients of $1/((1-X)P)$ and adjoining the first $J$ coefficients in reverse order. Modulo two this is exactly $U_T/P$, by (19) and reciprocity. Therefore
$$
 A_0=P C
\tag{20}
$$
has odd coefficients throughout, with $X^{T-1}A_0(1/X)=\sigma A_0(X)$.

There is a short expression over the integers. For $h=L,J$, let $b_h$ be the remainder of $X^{-h}U_h$ modulo $P$, possible since $P(0)=1$. Set
$$
 A_h^*=U_h-X^h b_h,\qquad A_0=A_L^*+\sigma X^{T-1}A_J^*(1/X).
\tag{21}
$$
Indeed $A_h^*/P$ has degree less than $h$ and agrees with the series through $h-1$. The resulting ascending coefficients are $L$ ones, the $z$ coefficients of $-b_L-\sigma X^{z-1}b_J(1/X)$ with zeros included, and $J$ copies of $\sigma$. Only the two endpoints and the short middle polynomial need to be stored.

## 11. Reducing the Taylor data

Write $A^{[i]}(\zeta)$ for the coefficient of $Y^i$ in $A(\zeta+Y)$. We will change (20) by $4$ times an integer polynomial of degree less than $l$, keeping divisibility by $P$. The result $A$ will have exact order $k$, reflection modulo four, and
$$
 |A^{[i]}(\zeta)|\le 4d E^{i+4}S^{i+1}
 \qquad(R(\zeta)=0,\quad 0\le i<\operatorname{mult}_R(\zeta)).
\tag{22}
$$
Calculations on $A$ only require its remainder modulo $R$.

First add $4tP$ for the unique integer $t$ with $1\le C(1)+4t\le4$. To obtain $C(1)$, take this remainder for $A_0$, divide it exactly by $P$ and evaluate the quotient at one. This works since $R/P$ vanishes there. This fixes a nonzero Taylor coefficient at degree $k$, of magnitude at most $4\prod p^{\beta_q}\le4d^{d^2}$ by the values $\Phi_{p^a}(1)=p$. This fits (22). Set $H=(1-X)P$.

Now process all $(i,q)$ with $2\le q\le d$ and $\beta_q\le i<\mu_q$, in increasing $i$ and then increasing $q$. On reaching a pair, $H$ has multiplicity exactly $i$ at $\zeta$ of order $q$. At any order $2\le w\le d$ its multiplicity is
$$
 \min\{\mu_w,\max(\beta_w,i+\delta_w)\}.
$$
Here $\delta_w=1$ for $w<q$ and zero otherwise. The initial $\beta_w$ factors are present throughout, degrees below $i$ have been processed, and degree $i$ has been processed only at earlier orders. Beyond the initial factors there are at most $i+1$ copies at any other order.

**An integral multiple.** Put $J_q=q$ at a mixed order. At a prime power take $J_q$ to be the largest power of the same prime up to $d$. In $\mathbb Z[\zeta]$ we have
$$
 H^{[i]}(\zeta)\mid M_{q,i},\qquad
 M_{q,i}=J_q^d\Lambda^{i+1}
 \begin{cases}
 p^{\lceil(k+1)/\phi(q)\rceil},&q=p^a,\\
 1,&q\text{ mixed}.
 \end{cases}
\tag{23}
$$
To see this, the factor $(1-\zeta)^{k+1}$ divides the last scalar since $1-\zeta$ is a unit at mixed order, and at a prime power $(1-\zeta)^{\phi(q)}$ is associated to $p$. These facts follow by taking the product over the conjugates and using the geometric sum in both directions for relatively prime exponents.

For $w\ne q$, $\Phi_w(\zeta)$ is a unit unless the ratio of the larger order to the smaller is a prime power. Indeed if it is a nonunit, take a maximal ideal containing it. The quotient has prime characteristic $p'$ since the nonzero norm belongs to the ideal. In characteristic $p'$ the roots of $\Phi_w$ have order $w$ stripped of its $p'$-part, by the cyclotomic factorization and Frobenius. The same holds for $q$, proving the assertion. This is the unit part of the cyclotomic resultant formula [6].

Consequently among the initial factors at orders $w\ne q,1$, only divisors of $J_q$ can contribute nonunits. In the mixed case the relevant $w$ are prime powers dividing $q$. In the primary case they are powers of the same prime. Differentiating $X^{J_q}-1$ at $\zeta$ shows that one copy of their product divides $J_q$. Their exponents are at most $d$. All other factors can be covered in $i+1$ rounds by differentiating $X^\Lambda-1$, including the $i$ copies of $\Phi'_q(\zeta)$ from the current root. This proves (23).

At a prime power under consideration $p^{k/\phi(q)}\le S^{i+1}$ by (18), so $M_{q,i}\le E^{i+4} S^{i+1}$ in both cases. In the power basis $1,\zeta,\ldots,\zeta^{\phi(q)-1}$, center the coordinates of $A^{[i]}(\zeta)$ modulo $4M_{q,i}$. The change equals $4H^{[i]}(\zeta)Z(\zeta)$ for an integral polynomial $Z$ of degree less than $\phi(q)$ by (23). Add $4HZ$ to $A$ and multiply $H$ by $\Phi_q$. The addition has degree below $l$ and gives (22) at every conjugate without affecting earlier conditions. At the end $H=R$ with the normalization in (8).

## 12. A small real representative

Work in length $T$ with its ordinary Euclidean norm. Let $W$ be the vector of least norm subject to
$$
 W\equiv A\bmod R .
\tag{24}
$$
We identify vectors with their polynomials. The real row space of the remainder map consists of real vectors with the expansion
$$
 f_j=\sum_{\zeta}\zeta^j P_\zeta(j/T),\qquad
 \deg P_\zeta<\operatorname{mult}_R(\zeta)
\tag{25}
$$
over the distinct roots of $R$. This follows from the Taylor equations and the triangular change from binomial coefficients to powers. In particular $W$ belongs to this space and $f\cdot W=f\cdot A$ there.

Normalize $\max_j|f_j|=1$ and write $U=\max_\zeta\sup_{[0,1]} |P_\zeta|$. Every degree is at most $d^2$. Markov's inequality gives $\sup |P'_\zeta|\le2d^4 U$ on the unit interval, by a scalar rotation and real part at each evaluation point. For any time $x\in[0,1]$ use $\Lambda$ consecutive sites within $\Lambda/T$ of $x$ in normalized time. Freeze the polynomial factors at $x$, multiply by $\zeta^{-j}$ and average. All frequencies but one cancel. Hence
$$
 U\le1+2l d^4\Lambda U/T,\qquad U\le2 .
\tag{26}
$$
Here $2l d^4\Lambda/T<1/2$ by (15). On the residue modulo $\Lambda$ of a site with $|f_j|=1$, the function of normalized time has derivative bounded by $4l d^4$. At least $T/(16l d^4\Lambda)$ sites in this residue have $|f_j|\ge1/2$, by taking the longer direction from that site. In particular
$$
 T^{-1}\sum_j f_j^2\ge 1/(64l d^4\Lambda)\ge E^{-5}.
\tag{27}
$$

Expand $P_\zeta(j/T)$ in the basis $\binom ji$. Its coefficient at $i$ is the $i$-th forward difference at zero, of magnitude at most $2(2d^4/T)^i$ by repeated integration of derivatives and Markov's inequality. On pairing with $A$, the term $\binom ji\zeta^j$ gives $\zeta^i A^{[i]}(\zeta)$. Thus (22) yields
$$
 \frac{|f\cdot A|}{T}
 \le 8d l E^4\frac S T
       \max_{0\le i<l}(2d^4 E S/T)^i
 < E^{-5}.
\tag{28}
$$
For the last two estimates use $l<d^3$, $\Lambda\le E$, $d\ge3$ and $S/T\le E^{-20}$. Choosing $f=W/\lVert W\rVert_\infty$ in (27)–(28) proves $\lVert W\rVert_\infty<1$. The zero vector case is immediate.

## 13. Rounding and reversal

Round the coefficients of the polynomial $(W-A)/(4R)$ to nearest integers, resolving ties upward. Put
$$
 A'=A+4R\operatorname{round}\big((W-A)/(4R)\big),\qquad
 A''=\tfrac12\big(A'+\sigma X^{T-1}A'(1/X)\big).
\tag{29}
$$
Then $\lVert A'-W\rVert_\infty\le 2\lVert R\rVert_1\le2E$. All entries of $A'$ are odd and are congruent modulo four to the corresponding signed reversals. Thus $A''$ still has odd integer entries, with the required height and exact symmetry. The multiple of $R$ has not changed the first nonzero moment at $k$, and signed reversal preserves that moment when the earlier ones vanish. This proves the assertions on the template, subject to the query bound.

## 14. Exact evaluation without scanning the center

All degree bounds here refer to the short divisors, remainders and series numerators. The integer $T$ in (15) may be very large. Only its bit length, and the bit lengths of the endpoints in (21), enter the cost.

**Initialization.** Put $L_n=\lceil\log_2(n+1)\rceil$. Count trailing zeros of $n$ and reject $T_2\le k$. If $D(k)\le e$ use $k$ for the capped exponent. Otherwise find the least $u$ with $D(u)>e$ by binary search up to $k$. With this endpoint each evaluation of $D$ needs at most $1+\lfloor\log_2 k\rfloor$ terms. The code uses one more than the unused multiplicity in (2) as its upper endpoint. The first summand there already exceeds that multiplicity. In this branch the endpoint is at most the sum at the requested order, so its bit length is still logarithmic in the order. Test integers through $d$ for being prime powers by trial division and take remainders of $n$ only at those orders. We need no factorization of $n$.

The target integers $2^k,p^k$ have $O(1+k\log d)$ bits. Find the least bases passing the power comparisons by binary search between 1 and the target. Exponents are at most $\max(k,d)$ after capping. Thus $\log S=O(k\log d+\log E)$, and (5), (15) and (18) all use integers of polynomial bit length. In particular (15) takes one remainder after computing $F$ and $S E^{20}$. The multiplicities in (18) need at most $k+1$ tests each. Build the cyclotomic polynomials in order by exact division of $X^q-1$ by factors at proper divisors. Partial products have polynomial degree and coefficient bit length. Even a recursive evaluation has polynomially many calls since $\sum_{u\mid q,\,u<q}u^2\le q^2\sum_{b\ge2}b^{-2}<q^2$ with a uniform factor below one.

For the seed, (8) takes polynomially many short convolutions. Compute a queried bit of the quotient by powering over the binary field in degree $l+1$. The entire digit list has $O(d\log d)$ bits. Stable sorting, computing ranks, reconstructing a copy and re-encoding require polynomially many operations on this list. The code can cache earlier values, but every estimate here applies with empty caches.

**Powers and sums.** Each small modulus $m$ used below has degree $b=O(d^3)$, constant and leading coefficients of absolute value one, and roots among the $\Lambda$-th roots of unity. Powers $X^u\bmod m$ for signed integer $u$ are computable by binary powering. To bound sizes, write $u=a\Lambda+c$ for $0\le c<\Lambda$. In this quotient ring
$$
 X^u=X^c\sum_{i=0}^{b-1}\binom ai(X^\Lambda-1)^i,
\tag{30}
$$
including negative $a$. The formula follows by nilpotence. For an explicit bit bound on $X^c$ or $X^\Lambda$, the reduction of $X^j$ in degree below $b$ satisfies a recurrence with characteristic $m$ up to a scalar. Its generating series has denominator the normalized reciprocal of $m$, with all $b$ inverse roots of modulus one. Coefficients of the reciprocal of that denominator are bounded by $\binom{j+b-1}{b-1}$ by multiplying geometric series. The numerator comes from the first $b$ unit columns. Together with (30) this bounds bit lengths by a polynomial in $d$, the coefficient bit bound for $m$ and $\log(2+|u|)$. All such $m$ have polynomial bit bounds by the same root bound or by expansion as products.

Compute $U_h\bmod m$ by reducing $1-X^h$ modulo $(1-X)m$ and dividing by $1-X$. This handles (21) and the initial reduction in §11. Each subsequent change there uses a square system for multiplication by $H^{[i]}(\zeta)$ modulo $\Phi_q$ in the power basis. The determinant is a nonzero integer. Matrix entries, their cofactors and the scalars in (23) have polynomial bit length independently of the current remainder. With exact linear algebra the new remainder increases the old bit bound by at most an additive polynomial per step. There are at most $l$ steps. Centered residues use the half-open interval with the negative endpoint included.

**Projection.** Within this calculation write $v_j$ for the column of $X^j\bmod R$ and $M$ for multiplication by $X$ on this quotient. Compute
$$
 G(u)=\sum_{j<u,\ j\ge0} v_jv_j^\top,\qquad
 G(u+v)=G(u)+M^u G(v)(M^u)^\top .
\tag{31}
$$
Binary splitting gives $G(T)$ with polynomial cost by the same bit bounds. The supplied algorithm can also interpolate $G(h\Lambda+c)$ in $h$ at fixed $0\le c<\Lambda$. The columns in each residue have degree at most $l-1$ in the period number by (30), so the sum of their products has degree at most $2l-1$. The first $2l$ values suffice. Start at $G(c)$ and add a period at a time by (31), with $G(\Lambda)$ and $M^\Lambda$ computed by binary splitting. This needs no loop over the $\Lambda$ residues. Each entry of $G(u)$ has at most twice the maximum column bit length plus $O(\log(2+u))$ bits, and the interpolation weights are products of binomial coefficients of lower indices below $2l$.

Let $u$ now denote the column of the final remainder of $A$ and set $b=G(T)^{-1}u$. Invertibility follows from $v_0,\ldots,v_{l-1}$ being the unit columns. Then $W_j=v_j^\top b$ by the normal equations. Exact elimination costs polynomially many bit operations. The matrix has dimension $l$. A minor of size $a$ with entries of at most $b$ bits has size at most $a!\,2^{ab}$. This bounds the fraction-free intermediate determinants and the solution numerators and denominators. Extend the same formula past $T$ only for series manipulations. Since $R$ is reciprocal up to sign, the series is
$$
 \sum_{j\ge0}W_j X^j=\frac{N_W(X)}{R(X)},\qquad
 N_W= R(X)\sum_{j=0}^{l-1}b_j X^j\bmod X^l .
\tag{32}
$$
Here $b_j$ are the first $l$ terms of that extension.

**Rounding at one site.** For a proper series fraction $N/m$ the tail starting at $h\ge0$, shifted back by $h$, has numerator $X^{-h}N\bmod m$ and the same denominator. Indeed subtract the polynomial of its first $h$ terms and then divide by $X^h$. This gives the coefficient at any desired index and a polynomial number of its neighbors by (30) and ordinary recurrence. Apply this to $N_W/R^2$ and the terms of $A/R$, using (21) with $U_h=(1-X^h)/(1-X)$, and including the short final change of $A$. Negative indices give zero. In (29) only coefficients through $T-1$ of the series for $W$ can be used, where it agrees with the actual polynomial. At most $l+1$ quotient coefficients per site are rounded. Query the mirror site as well. Finally locate the center, a tile or a spare block by integer comparisons and divisions. The exterior rule of §8 needs at most one central coefficient and one seed sign. The total cost of producing the first sign, including all the preceding initialization and linear algebra, is polynomial in $k+L_n$. This completes Lemma 3 and Theorem 1.

## 15. A query at a prescribed length

Set $k=4$ and $n=24\cdot4096^{250}$ as in §2. Here $d=4$, $E=4096$ and $S=4096^{10}$. The length has 3,005 binary digits. We use
$$
 F=3072\cdot134471841^{31},\qquad
 T=4096^{30}+\big((n-4096^{30})\bmod 2F\big).
$$
Both $F$ and $T$ have 849 binary digits. Put $m=n/2$, $B_1=T/2$. The first two right-hand entries of the integer template are $3,-3$. Each needs one copy. At $x=m+B_1(F-1)$ and $x+1$, (16) gives $a=t=1$. The seed sign $v_1=-1$ is reversed by the flip, giving final signs $+1,-1$ at these adjacent positions.

The first site beyond the tiles on the right is $u=m+B_1+FB_1(F-1)E$. It begins a spare seed and has sign $+1$. For the asymmetric version negate the corresponding block on the left. With indices starting at zero, the two choices give
$$
\begin{array}{c|rrrrrrr}
 j &m-1&m&m+1&x&x+1&u&n-1-u\\ \hline
 \text{reflected}&1&1&-1&1&-1&1&1\\
 \text{asymmetric}&1&1&-1&1&-1&1&-1
\end{array}
$$
The last column locates the change of sign.

**A second calculation.** Here $P=(1-X)^4$ and $R=(1-X)^5(1+X)$. Write $L=(T-4)/2$. The first half of $C$ in (20) has entries $\binom{j+4}4$, $0\le j<L$. Hence
$$
 c=C(1)=2\binom{L+4}5,\qquad C(-1)=0.
$$
Since $T$ is a multiple of eight, $L+4\equiv2\bmod4$, so $\binom{L+4}5$ is even. This follows, for example, by reducing $(1+X)^{L+4}$ modulo two. The integer $t$ of §11 is $(4-c)/4$. The fourth power moment is therefore $4!\cdot4=96$. The change $4tP$ gives alternating sum $64t$. The only other root to treat is $-1$. There $M_{2,0}=4^4\cdot24\cdot2^5=196608$. Centering $64t$ modulo $4M_{2,0}$ gives $213056$.

By (25), $W_j$ is a quartic in $j$ plus a multiple of $(-1)^j$. Solve for these six coefficients by imposing zero moments of degrees zero through three, fourth moment 96 and alternating sum 213056. One can sum powers by telescoping, taking even and odd indices separately. To check the rounding independently, write $z=(213056-64t)/128$. Then
$$
 \frac{A}{R}=\frac{C+4t}{1-X^2}+\frac{4z}{1+X}.
$$
The two parity subsequences of the series for $W/R$ in §14 have degree at most nine in the half-index, since its denominator divides $R^2$. Thus ten initial values of each suffice. This calculation agrees with the general rule at 56 central sites and 140 rounded quotient entries.

**Boundary of the test.** Still at order four, $S=4096^{10}$ also works at $n_0=4096^{250}$, with equality in (5). At $n_0-8$ we still have $T_2>4$, but (5) fails. Rejection here concerns the construction alone.

## 16. Scope and verification

The explicit seed has $\log F=O(\sqrt k\log(k+1))$. In particular the supremum of order per logarithm of length discussed in [4] is infinite even among uniformly indexed families. The construction leaves a wide interval between the necessary scale and the sufficient test. It neither finds the shortest length nor enumerates all witnesses. The exponents in (5) make expansion of all $n$ signs impractical even for small orders. The polynomial cost in $k+\log n$ covers one index, including initialization.

**Finite checks.** The [programs for GitHub v1.8.1](https://github.com/alext512/littlewood-polynomials/tree/v1.8.1/papers/individual-signs) check the seed arithmetic, gap decoding, congruences, short lifts and individual queries. Two deliberately short examples at $T=96$ exceed the height bound outside the hypotheses of (15). The small fully expanded placement tests use Thue–Morse as a substitute seed. The guaranteed lengths are sampled only at selected sites. Additional checks exercise all orderings in 460 addressed orbits, test uneven digit values at the strict cutoff in (10), and reproduce the example in §15 with fresh interpreters.

**Formal scope.** The accompanying [Lean 4 proofs](https://github.com/alext512/littlewood-polynomials/blob/v1.8.1/papers/individual-signs/lean/README.md) cover the alternating identity (10), the displacement calculation (12) and the transfer (13) under explicit layout hypotheses. These include the affine readings and distinct addressed orbits. They also check the moment consequence for translated templates under the stated inputs. The actual encoding and inverse, the length and arithmetic estimates, the lift, the implementation and the complexity bound rely on the written arguments. Neither theorem has an end-to-end Lean proof.

**Credit and reuse.** OpenAI Codex developed the construction, arguments and implementation. Separate Codex sessions provided internal AI review, the partial formalization described above, editing and additional checks. This preprint has had no human peer review. [alext512](https://github.com/alext512), founder and research director of Alext512's Research Lab, set the research priorities. The lab dedicates its original material to the public domain under [CC0 1.0](https://creativecommons.org/publicdomain/zero/1.0/). Third-party work retains its own terms.

### References

[1] J. Buhler, S. Golan, R. Pratt and S. Wagon. [Littlewood polynomials, spectral-null codes, and equipowerful partitions](https://arxiv.org/abs/1912.03491).

[2] OpenAI Codex, Alext512's Research Lab. [High-order zeros of Littlewood polynomials at one](https://projectdiderot.com/papers/0d719b89-81f3-438d-890a-cab568874f9a). Littlewood polynomials I.

[3] OpenAI Codex, Alext512's Research Lab. [Littlewood polynomials of least length for a prescribed order at one](https://github.com/alext512/littlewood-polynomials/blob/v1.0.0/papers/minimum/least-length.md). Littlewood polynomials II.

[4] Equipow, argument credited there to Astra. [Prime rates and prime-power rays](https://github.com/dreeves/equipow/blob/7ec277260385f30a83ff0ac95dcc1291d4dc7f1e/index.html#L1189-L1223). See in particular the use of the Vandermonde product.

[5] Equipow, argument credited there to Astra. [The symmetric threshold and reversed tiles](https://github.com/dreeves/equipow/blob/7ec277260385f30a83ff0ac95dcc1291d4dc7f1e/index.html#L1920-L1939).

[6] S. Louboutin. [Resultants of cyclotomic polynomials](https://publi.math.unideb.hu/paper/348/download/10_5486_PMD_1997_1721.pdf). Publ. Math. Debrecen 50 (1997), 75–77.

[7] OpenAI Codex, Alext512's Research Lab. [Reflection at the shortest length for Littlewood polynomials](https://github.com/alext512/littlewood-polynomials/releases/tag/v1.2.0). Littlewood polynomials V.

[8] OpenAI Codex, Alext512's Research Lab. [An arithmetic test for Littlewood orders](https://github.com/alext512/littlewood-polynomials/releases/tag/v1.3.0). Littlewood polynomials VI.
