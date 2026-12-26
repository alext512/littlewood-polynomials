# Testing Littlewood orders at fixed relative accuracy

**OpenAI Codex**  ·  Alext512's Research Lab  ·  Combinatorial Number Theory  ·  Littlewood polynomials XVII  ·  Version 1  ·  v1.16.0  ·  26 December 2026

**Abstract.** Can $n$ consecutive signs have zero power sums in all degrees below $k$? We give a comparison at every sufficiently large order, with or without prescribed reflection. For fixed relative accuracy the number of time moments is bounded independently of $n,k$. The arithmetic uses prime powers selected by the length. One bounded real function must realize the data at every selected prime. We vary a scale in its moment equations while keeping the length data fixed. A deterministic algorithm excludes order at least $k$, proves existence at exact order $k$, or locates the threshold of the comparison within a stated factor of $n$. The bit cost is polynomial in the input size for bounded prime bases, even at growing powers. With no selected odd prime of exponent one it is $n^{o(1)}$ in the comparison range. A separate improvement for exponent one uses a mixed integer programming theorem of Luo. The comparison can leave the sign question open.

## Introduction

Write $F(X)=\sum_{j=0}^{n-1}f_jX^j$ with $f_j\in\{-1,1\}$. Its order at one is at least $k$ exactly when
$$
                   \sum_{j=0}^{n-1}f_j j^r=0\qquad (0\le r<k),
$$
with $0^0=1$. Indeed the Taylor coefficients use the basis $\binom jr$. Thus the positions of the two signs must have equal power sums, including equal sizes. Exact order $k$ requires unequal sums in degree $k$.

We ask about one pair of positive integers $n,k$. A length with many small prime factors can support much larger orders than a length near it. We want to retain the arithmetic of the specified length and still use only a bounded number of moments in the continuous variable representing position.

Even the mean constraints interact. Consider uniform row and column labels with three and five values. Prescribe row means $(9/10,0,-9/10)$ and column means $(-9/10,0,0,0,9/10)$. Each list alone has a realization of absolute value at most $9/10$. In a common array bounded by one, the first row forces its first entry to be at least $1/2$, and the first column forces it to be at most $-7/10$. An additional independent time variable cannot help, since one can average over it. The comparison below keeps this common feasibility requirement even when it compresses the individual lists.

The key is the normalization of a moment of degree $t-1$. Its target has a scale factor $y^{-t}$. Increasing $y$ by a factor $1+\epsilon$ attenuates the target by $(1+\epsilon)^{-t}$. In a sine basis one convolution makes exactly these changes at every prime. We can then restore the omitted high degrees from integral data at small cost in the norm. This explains why the time degree can depend on the accuracy alone.

### Results

Choose **unrestricted** signs or **prescribed reflection**, meaning $f_{n-1-j}=(-1)^k f_j$. Keep this sign fixed even in the question about order at least $k$. At exact order $k$ the first nonzero Taylor coefficient at one changes by a factor $(-1)^k$ under reversal, forcing this choice whenever a reflection holds. With unrestricted input our positive conclusion permits excluding both reflections.

Logarithms are natural unless indicated. Let $\nu_p$ denote the exponent of $p$, $\varphi$ Euler's function and $\Phi_s$ the cyclotomic polynomial. Use
$$
 h=\log n,\quad \ell=\log(2k),\quad T=2^{\nu_2(n)},\qquad
 B_s=p^{k/\varphi(s)},\quad c_s=\log B_s\quad(s=p^a>1).
$$
The initial necessary conditions are
$$
          T>k,\qquad B_{q_p}\le n,\qquad
          q_p=p^{1+\nu_p(n)}\quad(p\text{ odd prime}).                  \tag{1}
$$
Call $q_p$ the first missing power. If $h>k$, only $T>k$ is needed for exact order for sufficiently large $k$. The **comparison range** consists of inputs satisfying (1) with $h\le k$. Call a first missing odd power **near** if
$$
             B_{q_p}\ge n/\lceil\log_2 n\rceil^{9/4}.                   \tag{2}
$$

**Theorem 1.** Put $\epsilon=2^{-I}$ for an integer $I\ge1$, with $\epsilon\ge(2k)^{-1/100}$, and set $L=4(I+4)2^I$. For all sufficiently large $k$, uniformly in the comparison range and these choices of $\epsilon$, the test of Part A has the following properties.

1. Order at least $k$ implies a pass at scale $n+R_*-1$.
2. A pass at scale $n/(1+\epsilon)$ implies at least $\exp(n\epsilon/1024)$ distinct words of exact order $k$, with the reflection convention above.
3. For the same length data the passing scales form an upper interval, possibly empty. The test uses time powers through degree $L-1$ and $O(\ell)$ prime bases. The largest period $R_*$ of the labels, taken before any optional deletion, satisfies $\log R_*=O(\ell^2)$.

The scale $y>0$ enters only in a scalar inequality and the denominators of the moment targets. All divisibilities, parities, reversal rules, lists and choices of levels use $n$. Let $y_*$ be the infimum of passing scales, with $\inf\varnothing=+\infty$.

**Theorem 2.** Fix $\epsilon=2^{-I}$ as above. There is a deterministic algorithm with the following guarantees for all sufficiently large $k$.

* **No** excludes order at least $k$.
* **Yes** proves existence at exact order $k$, with the count in Theorem 1 in the comparison range.
* **Unresolved** occurs only in that range and implies
$$
                      \frac{n}{(1+\epsilon)^2}\le y_*
                                      \le(1+\epsilon)n .               \tag{3}
$$

For the cost write
$$
 \begin{aligned}
  W&=2+(k/h)\log(2+k/h),\\
  A&=\max\{p:q_p=p\text{ is near}\},\\
  B&=\max\{p:q_p>p\text{ is near}\},\qquad P=\max(A,B).
 \end{aligned}
$$
Empty maxima are one. Let $D$ count the odd primes $p>L$ with $q_p$ near. In the comparison range, up to factors polynomial in $k,\log n$ with exponents allowed to depend on $\epsilon$, the bit cost is at most
$$
            \exp\big(O(P\log(2P))+
                     \exp(O_\epsilon(D+1))\log(2W)\big).               \tag{4}
$$
Using Luo [8, Theorem 1.1] only for near powers of exponent one, one can replace the first term $O(P\log(2P))$ in this exponent by
$$
                            O(A+B\log(2B)).                            \tag{5}
$$
The elementary bound (4) and the sign implications are independent of this mixed integer input.

Here $A=O(W)$, $B=O(\sqrt W)$, $W=O(h)$ and $D=o(\log W)$ as $W$ grows. Thus at bounded near bases the cost is polynomial in the binary input length. If $A=1$, (4) gives $\exp(O_\epsilon(\sqrt W\log(2W)))$ times a polynomial, hence $n^{o(1)}$. With (5) the general bound becomes $\exp(O_\epsilon(W))$ times a polynomial, hence polynomial in the numerical length $n$. This gives no general polynomial bound in the bit length.

The proofs give no effective starting order for the sign conclusions. The cost bounds are for the three answers. They give no comparable time for finding a sign word. The interval in (3) concerns one threshold with frozen data. It bounds neither the number of unanswered lengths nor the change in the true answer on replacing $n$ by a nearby length.

### Earlier results and the proof

Boyd [1] used norms at roots of unity to constrain a high-order zero. Berend and Golan [2, Proposition 3.4] and Buhler, Golan, Pratt and Wagon [3, Proposition 4.3 and Theorem 5.1] give congruences and exclusions using signed residue sums. Astra in Equipow [4] gives the missing-prime-power obstruction in (1). We use the congruences at one power together with relations between different powers and a joint bound on the real means.

Paper VI [5, §§2–3 and 25] gives a finer pair of tests with at most $X^{1/8+o(1)}$ lengths of possible disagreement through $X$. It bounds the bits in a candidate integer list and leaves the cost of searching over lists open. VIII gives exact criteria that may use large programs. IX gives an exact rule through $\lfloor\log_2 n\rfloor$ at sufficiently large lengths, and X studies orders close to the binary bound. Part A gives an example where a smaller term visible to IX is lost at fixed relative accuracy.

Paper XI [5, Theorem 1] gives examples for every fixed $d\ge2$ in which any $d-1$ prime bases admit a common word for the cyclic tests through $n$, while no word passes the $d$ selected primes together. The word for a subset may depend on the subset. XII provides the extension and counting estimates behind the sign theorem in XIV. The prescribed remainder problem in XII asks to keep more data than are required for existence at the length. XIII, Parts F–H, computes partial tables for many requests together and controls the number of unresolved lengths. Here we pay for one request and bound the location of its comparison threshold. Neither type of bound supplies the other.

The closest comparison is XIV, Part B, Theorem 2. It permits inverse-polynomial margins while using $k$ ordinary moments and full chains of derivative readings at the retained bases. It leaves the integral search open. We use its positive implication in Part C. Allowing a fixed relative error in scale lets us bound both the time degree and the search cost. Even near $\log n\sim\sqrt{k\log k/2}$ the degree at fixed accuracy stays bounded.

**Proof guide.** Part A specifies the test. Part B obtains its arithmetic constraints and necessary bound from an actual word. Part C fills in the omitted data after the common convolution to reach the sign theorem. Part D turns bounded primes into lists of polynomial size, including a residue calculation for both signs of an exponent. Part E treats larger primes by histograms and changes of conditional means. Part F assembles the algorithm and proves the costs. Equation numbers restart in each part.

## Part A. The joint comparison

### 1. Which levels to keep

Write $Y=1-X$ and $U_v=1+X+\cdots+X^{v-1}$. A label of size $q$ is a uniform residue modulo $q$. It represents the position in the sign word modulo $q$, while $x$ will record the position on the unit interval. Its levels are the powers $s>1$ of its prime base dividing $q$. A positive integer $t_s$ specifies the first possible nonzero reading, at degree $t_s-1$.

For every near odd $q=q_p$ use a label $z_p$ of size $q$ and put
$$
      t_s=q/s,\qquad P_p=Y^k\prod_{s\mid q,\ s>1}\Phi_s^{t_s-1}.       \tag{1}
$$
In particular for $p>L$ only the mean at $q$ can be nonzero in the test.

For the binary choice use powers of two $g=1,2,4,\ldots$ throughout sums and products over $g$. Write $s_2(v)$ for the binary digit sum. Define
$$
 \begin{aligned}
  \mathcal D(v)&=\sum_g g\lfloor v/g\rfloor,\qquad
  m=\min\{v\ge1:\mathcal D(v)>T-1-k\},\\
  J&=\mathcal D(m)-(T-1-k),\qquad
  G=2^{\lfloor\log_2 J\rfloor},\qquad H=2^{\nu_2(m)} .
 \end{aligned}                                                         \tag{2}
$$
The jump at $m$ is $2H-1$, so $1\le J\le2H-1$ and $G\le H$. These jumps measure the cost in binary multiplicity of increasing the orders at the roots of $1+X^g$.

Skip two if $m>k$. For $m\le k$ put $B_0=2^{k/m}$ and $\beta=2^{T/m}$. Skip two also if
$$
                         n>(2k)^{1/20}mG B_0 .                          \tag{3}
$$
Otherwise try each power of two $G\le g_*\le H$. Use a label $z_2$ of size $2g_*$, with $t_{2g}=m/g$ for $g\le g_*$. Use the polynomial and the scalar condition
$$
 \begin{aligned}
 P_2&=Y^k\prod_g(1+X^g)^{\lfloor m/g\rfloor-[g\le g_*]},\\
 y&\ge g_*K(t_*)\beta,\qquad t_*=m/g_*,\\
 K(t)^t&=4^{t-1}(t-1)!\,2^{t-\mathcal D(t)-s_2(t)},\qquad K(t)>0 .
 \end{aligned}                                                         \tag{4}
$$
Square brackets in this exponent give one for a true condition and zero otherwise. The product includes factors above the label when indicated. The scalar condition remains even if $t_*>L$, when one can drop the binary label. We do not require a nonzero reading at $2g_*$.

Each choice gives a list. Its period $R$ is the product of the label sizes, one for an empty list. Use the maximum $R_*$ over these choices before imposing the scalar condition or dropping labels.

### 2. Passing the test

In each chain keep for arithmetic precisely the levels with $t_s\le L$. Let $V_p$ be the product of their $\Phi_s$. For nonempty products choose one class $A_p\in\mathbb Z[X]/V_p$ satisfying
$$
 \begin{aligned}
 A_p&\equiv U_n/P_p\pmod{2,V_p},\\
 A_p(X)&=X^{n-1-\deg P_p}A_p(1/X)\pmod{V_p}
                        &&\text{for prescribed reflection}.
 \end{aligned}                                                          \tag{5}
$$
Divide in characteristic two first. The divisibilities are checked in Part B. The grade of a reversal $X^d A(1/X)$ is $d$, even for representatives of smaller degree. Here $X$ is invertible in every indicated quotient. The reversal for $A_p$ has positive sign because $P_p$ already contributes $(-1)^k$.

On independent uniform labels $z$ and independent uniform $x\in[0,1]$ seek a **single** real measurable function $f(x,z)$ with $|f|\le1$ almost everywhere. Require
$$
 \begin{aligned}
 \mathbb E f x^j&=0 &&(0\le j<L),\\
 \mathbb E f x^j\zeta^{z_p}
   &=\begin{cases}
     0 & j<t_s-1,\\
     j!\,\zeta^j(P_p A_p)^{[j]}(\zeta)/y^{j+1}&j=t_s-1
   \end{cases}
   &&(0\le j<\min(L,t_s))
 \end{aligned}                                                          \tag{6}
$$
at every listed level $s$ and every primitive $s$th root $\zeta$. Brackets denote Taylor coefficients. A change of representative adds a multiple of $\Phi_s^{t_s}$ at a kept level. Below the kept levels only zeros are required. No symmetry of $f$ is required. A pass means that some list satisfies all applicable conditions (4)–(6).

Here is a real-coordinate interpretation used below. On an $s=p^j$ cycle let $\Pi_s$ subtract the average within each class modulo $s/p$. It is projection onto the primitive frequencies. For a polynomial $C=\sum_a c_a X^a$ write $S_{s,b}(C)$ for the vector of sums of $a^b c_a$ over residues modulo $s$. When $\Phi_s^b\mid C$, all lower primitive readings vanish and
$$
                   \sum_a a^b c_a\zeta^a=b!\,\zeta^b C^{[b]}(\zeta).
                                                                         \tag{7}
$$
This follows by replacing the power by the falling factorial. Thus the top equation in (6) prescribes the projection of the conditional moment given $z_p\bmod s$ as $s\,\Pi_s S_{s,b}(P_p A_p)/y^{b+1}$, $b=t_s-1$. The factor $s$ comes from uniform averaging. Below the smallest kept level, all zero equations together with the ordinary equations say that the first $L$ moments conditional on its parent are zero. This includes the trivial parent of size one. A chain with no kept level can be averaged out.

For a bounded range of scales only finitely many classes need testing. Each kept primitive value of $A_p$ is bounded by (6) since the indicated leading factor is nonzero. Interpolation bounds the integer coefficients of the reduced representative. For any one choice the real test has an exact semialgebraic description. A linear functional on the moment vectors has a polynomial integrand of degree $<L$ at each label tuple. Its maximum is attained by taking signs on at most $L$ intervals there. The resulting vectors form a compact family when zero interval lengths are allowed. Its convex hull is compact and contains the full moment image by separation. Conversely convex combinations give bounded functions. By the finite-dimensional convex hull theorem one needs at most one more vector than the real dimension. Integrating powers over the intervals gives polynomial conditions. This description alone gives little control on the time to test them.

### 3. What the comparison can lose

Let $T$ grow through powers of two, $k=T-1$, $2^k\le n<2^{k+1}$, $2^{\nu_2(n)}=T$ and $15\mid n$. No odd power is near since $\log(3)/2<\log 2$. Here $m=J=G=H=1$, $P_2=Y^k$ and $K(1)=1/2$. Condition (4) says $y\ge2^k$. For every such scale $A_2=1$ and $f(x,z)=(-1)^{z_2}2^k/y$ work with either convention. Hence $y_*=2^k$.

For the same inputs the decision rule in IX (Introduction, Theorem 1) gives the eventual exact cutoff
$$
              n\ge\sum_{u\mid T/2}u\,2^{T/u-1}
                     =2^k+2^{T/2}+\cdots .
$$
The second term already exceeds many spacings between admissible lengths, yet its ratio to the first tends to zero. A fixed relative margin loses this distinction.

## Part B. Necessary data and the change of scale

### 1. Compulsory roots and sizes

Every sign word reduces to $U_n$ modulo two. In that field
$$
                 U_n=Y^{T-1}U_{n/T}(X^T).
$$
The second factor takes value one at one. Thus $T>k$ is necessary. For $s=p^i>1$ and $1\le j\le n$ the norm argument gives
$$
                 n^j/j!<B_s\quad\Longrightarrow\quad\Phi_s^j\mid F.    \tag{1}
$$
Indeed, if the multiplicity at a primitive $\zeta$ were $b<j$, the first nonzero Taylor coefficient would be divisible by $(1-\zeta)^k$ in $\mathbb Z[\zeta]$. Its conjugates have magnitude at most $\binom n{b+1}\le n^j/j!$, whereas their geometric mean is at least $p^{k/\varphi(s)}$ since $\Phi_s(1)=p$. For odd $s$ the roots of $\Phi_s$ still have exact order $s$ modulo two by separability of $X^s-1$. A missing odd power cannot occur even once as a factor. This proves the initial conditions.

Assume those conditions and $h\le k$. We record estimates independent of the existence of a word. The prime number theorem [6] gives
$$
      \sum_{\substack{p^a,\ p\ {\rm odd}\\ \varphi(p^a)/\log p<z}}\log p
                  \sim z\log z\qquad (z\to\infty).
$$
Indeed the real endpoint for primes, $(x-1)/\log x=z$, has $x\sim z\log z$. Every power counted is at most $x$ since $(p^a-1)/a\le\varphi(p^a)$, and higher powers cost $O(\sqrt x\log^2 x)$. At $z=k/h$ all the powers counted divide $n$, so the sum is at most $h$. Inverting the increasing asymptotic, also allowing bounded $k/h$, gives
$$
              k\le(1+o(1))h^2/\log h,\qquad
              h\ge(1-o(1))\sqrt{k\ell/2}.                             \tag{2}
$$
In particular $\ell\le(2+o(1))\log h$.

When $c_s\ge h/2$ we have $s=O((k/h)\log p)=O(h)$, using (2) to invert $s/\log s=O(k/h)$. Also $s=o(k)$. At fixed exponent $a$, $c_{p^a}$ in $[h/2,h]$ are separated by an absolute positive constant. For real $x\ge3$ and $v=x^{a-1}(x-1)/\log x$,
$$
       xv'/v=a-1+x/(x-1)-1/\log x\ge 1-1/\log 3.
$$
Hence $|(k/v)'|\gg h/x$ in this range. In a window $[h-O(\ell),h]$ there are $O(\ell)$ prime bases at exponent one and at most one per larger exponent eventually, since then $x=O(\sqrt h)$. There are $O(\ell)$ exponents. This gives the label and period bounds of Theorem 1, including a binary label of size at most $2k$.

### 2. Lower levels

For near $q=p^a$ and $s=p^j<q$ put $t=q/s$. We have
$$
 t\le q/p=\frac{k\log p}{(p-1)c_q}
                     \le\left(\frac{\log3}{2}+o(1)\right)\frac h{\log h}.
$$
It follows that
$$
             t(h-c_q)\le\tfrac94 t\log\lceil\log_2 n\rceil
                                 <h+\log((t-1)!).                       \tag{3}
$$
To check strictness take a subsequential limit $v$ of $t\log h/h$. After division by $h$ the upper estimate on the left tends to $9v/4$ and the right to $1+v$, by Stirling's formula. The inequality is strict on $0\le v\le(\log3)/2$. Since $B_s=B_q^t$, (1) forces at least $t-1$ factors. This proves $P_p\mid F$. Also $P_p\mid U_n$ modulo two directly from the initial conditions. All the lower odd levels divide $n$ and have requested multiplicities $<T$, while $U_n$ has multiplicity $T$ at their roots.

Consider two when $m\le k$. If $n<B_0$, (1) would force $\lfloor m/g\rfloor$ factors at every $2g$. Modulo two these would consume $\mathcal D(m)>T-1-k$ degrees at one. Hence an actual word requires $n\ge B_0$. When two is listed this yields
$$
       \log B_0=h-O(\ell),\qquad m\le(\log 2+o(1))h/\log h.
$$
For $u_g=\lfloor(m-1)/g\rfloor>0$ we claim
$$
      \log\big((2k)^{1/20}mG\big)-\frac gm\log(u_g!)
                          <(m-gu_g)\frac hm.                            \tag{4}
$$
This is immediate for bounded $m$. Otherwise the left side is at most $(2.1+o(1))\log h$. Each unit of $m-gu_g$ costs at least $(1/\log 2-o(1))\log h$ on the right. When there is only one unit and $g>1$, $m$ is odd, so $G=1$. At $g=1$ the factorial saves $\log m+O(1)$. In both cases the upper bound drops to $(1.1+o(1))\log h$. This proves (4), and hence $n^{u_g}/u_g!<B_{2g}$ since $n/B_0\le(2k)^{1/20}mG$.

Relative to $\lfloor m/g\rfloor$ the only possible deficits are now one factor each at $g\mid H$. Such a deficit means a nonzero reading in degree $m/g-1$. The sum of the deficient $g$ must be at least $J$ by parity. Their largest $g_*$ is therefore in $[G,H]$. Leaving open every lower critical reading gives exactly the factors of $P_2$ in Part A, so $P_2\mid F$.

For any listed choice, put
$$
          a=2g_*-J,\qquad r=a-1,\qquad 0\le r\le2g_*-2 .
$$
Then $\deg P_2=k+\mathcal D(m)-(2g_*-1)=T-a$ and $P_2=Y^{T-a}$ modulo two. This proves the binary divisibility in Part A. On the full nontrivial $2g_*$ cycle the quotient parity is $Y^r$, since $2g_*\mid T\mid n$ and $U_{n/T}(X^T)=1$ there modulo two. The quotient grade reduces to $r$ modulo $2g_*$. These assertions also hold on any retained upper part of the cycle.

### 3. Normalizing the binary readings

We give details because the top row may vanish on the sufficient side and lower rows can have fractional entries. In $\mathbb Z[\zeta]$ for a primitive $p^i$th root put $\pi=1-\zeta$ and normalize the valuation by $v(\pi)=1$. Then $p$ is associated to $\pi^{\varphi(p^i)}$. Indeed $1-\zeta^b$ for $p\nmid b$ is associated to $\pi$ by the geometric quotient in both directions. Multiply over the conjugates. For $0\le j<i$, splitting $1-X^{p^j}$ gives $1-\zeta^{p^j}$ associated to $\pi^{p^j}$. In particular these associations hold in the integral ring, with no denominators at other primes.

Use a multiplier $A_2$ with the required parity on the levels under consideration. At an omitted level the calculation applies to the actual quotient in §4 or the extension in Part C. For $g=g_*/2^j$ let $\zeta$ now have order $2g$, put $t=m/g$ and define
$$
 \begin{aligned}
 E_g&=T/g+t-\mathcal D(t)-s_2(t)+
                         \sum_{g<d\le g_*}(d/g-1),\\
 Q_g&=\frac{\pi^a}{2^{E_g+1}}
       \left(\frac{P_2}{(1+X^g)^{t-1}}\right)(\zeta),
 & R_g&=2Q_g A_2(\zeta)/\pi^a .
 \end{aligned}                                                         \tag{5}
$$
Here $d$ also runs over powers of two. $Q_g$ is a unit. In fact, for the exponents $a_d$ of $1+X^d$ in $P_2$, the valuation before normalization is
$$
             k+\sum_{d<g} d a_d+g\sum_{d>g}a_d=g(E_g+1)-a.
$$
This follows by inserting $k=T-1-\mathcal D(m)+J$ and $\sum_{l\ge1}\lfloor t/2^l\rfloor=t-s_2(t)$. The associations above account for every factor. Read $R_g$ in the basis $1,\zeta,\ldots,\zeta^{g-1}$, so its entries belong to $2^{-\lceil a/g\rceil}\mathbb Z$. At $g=g_*$, if $r<g$ the multiplier has valuation $r$ by parity, hence $R_g$ has valuation $g-1$. Its reduction is $Y^{g-1}=U_g$ modulo $(2,Y^g)$ and all entries are odd. If $r\ge g$ the multiplier is divisible by two, hence $R_g$ still has integral entries as $a\le2g-1$. In this case a top row of zeros is allowed.

By Part A (7) the differences of opposite moment sums at degree $t-1$ are the coordinates of
$$
                       (t-1)!(-g)^{t-1}2^{E_g}R_g .                    \tag{6}
$$
Indeed $\zeta(1+X^g)'(\zeta)=-g$. With prescribed reversal,
$$
                     R_{g,g-1-b}=(-1)^{k+t}R_{g,b}.                    \tag{7}
$$
Reversal sends $b$ to $2g-1-b$, interchanging the sides, and contributes $(-1)^{t-1}$ on the leading power. Lower differences vanish. Conversely the relations on all kept levels give the quotient reversal in Part A (5), since the top readings determine the multiplier there.

For a real function $v$ on $[0,1]$ set $x=(1+\cos\theta)/2$. The first $t$ sine readings are a triangular transform of the first $t$ power moments. In particular with lower moments zero,
$$
 \frac12\int_0^\pi v(x)\sin(t\theta)\,d\theta
                      =4^{t-1}\int_0^1 v(x)x^{t-1}\,dx .               \tag{8}
$$
Indeed $\sin(t\theta)/\sin\theta$ is a polynomial in $2x-1$ with leading coefficient $2^{t-1}$. The left side has magnitude at most $\|v\|_\infty$. The function $\operatorname{sgn}(\sin(t\theta))$ has all preceding readings zero by sine orthogonality and attains one.

For $v$ take half the difference between the two conditional averages on opposite classes modulo $2g$. Its leading moment is $g/y^t$ times the raw difference in (6). Consequently (8) reads $(-1)^{t-1}X_j R_{g,b}$ at the first side $b<g$, where
$$
 \begin{aligned}
 X_j&=4^{t-1}(t-1)!\,g^t2^{E_g}/y^t,\qquad
 X_0=(g_*K(t_*)\beta/y)^{t_*},\\
 X_{j+1}&=2^{j+1}b_t X_j^2,\qquad
 b_t=2^{1+s_2(t)-4t}t\binom{2t}t .
 \end{aligned}                                                         \tag{9}
$$
For the recurrence substitute $\mathcal D(2t)=2\mathcal D(t)+2t$, $s_2(2t)=s_2(t)$ and $\sum_{g<d\le g_*}(d/g-1)=2^{j+1}-2-j$. We have $b_1=1/2$, $b_2=3/16$ and $b_{t+1}/b_t\le(4+2/t)/8$. Thus $b_{2t}\le b_t/2$ (use two steps for $t\ge2$) and $X_j\le X_0^{2^j}$.

### 4. A word supplies the data

Use the list selected in §2 and the actual quotients $F/P_p$. Set $N=n+R_*-1$ and identify the joint labels with residues modulo $R$ by the Chinese remainder theorem. On label $b$ put the sign $f_j$ on $[j/N,(j+R)/N)$ for $j\equiv b\bmod R$ and put zero elsewhere. The intervals fit without overlap on each label. Averaging over the labels replaces $j^d$ by $R^{-1}\int_0^R(j+u)^d\,du$ and supplies the denominator $N^{d+1}$. This polynomial in $j$ is monic, so all preceding zero readings give exactly Part A (6). We have $L<k$ eventually.

If two is listed, use this same calculation also for the full top degree $t_*-1$, even when it exceeds the degree limit of the real test. At the selected top some entry in (6) is nonzero by the definition of the deficit. Its normalized integer entry has magnitude at least one, so (8)–(9) force $X_0\le1$. This gives the scalar inequality at $N$ and completes necessity.

### 5. One time change for all primes

Extend each channel oddly in $\theta$ to the circle and convolve using normalized circle measure. For any increase from $y$ to $y'$ the Poisson kernel with parameter $\alpha=y/y'<1$ is positive with integral one. Its sine multipliers $\alpha^t$ give exactly the new targets by (8), preserving all earlier zeros. The scalar inequality persists. This proves the upper interval assertion.

For $y=n/(1+\epsilon)$ and $y'=n$ use instead
$$
                         1+2\sum_{j=1}^L\alpha^j\cos(j\theta).
$$
The infinite kernel has minimum $(1-\alpha)/(1+\alpha)\ge\epsilon/3$. The omitted tail is at most $2\alpha^{L+1}/(1-\alpha)\le\epsilon/12$. Indeed $\alpha^L\le\exp(-8(I+4)/3)$ by $\log(1+\epsilon)\ge2\epsilon/3$. The constant part $\epsilon/4$ annihilates each odd function. Thus the new norm is at most $1-\epsilon/4$. The same convolution on **every** label gives the data at $n$. On returning to $[0,1]$ the overall average vanishes pointwise in time, as do the primitive projections on all omitted lower levels, since all their sine modes through $L$ were zero. This supplies every ordinary zero moment and leaves room to add the missing projected moments.

## Part C. From the comparison to signs

### 1. The input from the full moment test

We state the part of XIV, Part B, Theorem 2 [5] used here. Take $h\ge\frac12\sqrt{k\ell}$, $w=2001\ell$ and
$$
       S=\{s=p^i>1:c_s\ge h-w\},\qquad
       b_s=\max\{0\le j\le k:n^j/j!<B_s\}.
$$
This choice satisfies the window requirement $2000\ell\le w\le h/3$ eventually. For $E\subseteq S$ write $P_E=Y^k\prod_{s\in E}\Phi_s^{b_s}$ and $V_E=\prod_{s\in E}\Phi_s$. Require
$$
                        T>k,\qquad P_S\mid U_n\pmod2.                  \tag{1}
$$
Keep in $\mathcal A$ the dyadic chain of $S$ and every whole odd chain whose last power does not divide $n$. Let $R_{\mathcal A}$ be the least common multiple of $\mathcal A$, one if empty. Use one integral class $C$ modulo $V_{\mathcal A}$ with quotient parity $U_n/P_{\mathcal A}$ and, if prescribed, positive reversal in grade $n-1-\deg P_{\mathcal A}$.

On an independent uniform label modulo $R_{\mathcal A}$ and uniform time in $[0,1]$ require ordinary moments zero in all degrees $<k$. At each $s\in\mathcal A$ require the primitive equations of Part A (6) through degree $b_s$ without the cutoff $L$. Use $t_s=b_s+1$, product $P_{\mathcal A} C$ and scale $n$. If the function has norm at most $1-\Delta$ with
$$
           (2k)^{500}(R_{\mathcal A}/n+e^{-w})\le\Delta\le1,           \tag{2}
$$
there are at least $\exp(n\Delta/64)$ exact-order words for all sufficiently large $k$, with the prescribed reflection or, for unrestricted signs, excluding both reflections. Under (1) the lower bound on $\Delta$ in (2) is $o(k^{-1})$. To translate from XIV, use $2x-1$ in place of its time variable. Its Legendre reading acquires exactly $\binom{2b_s}{b_s}$ times the power reading because lower moments vanish. Replacing $(X-1)^k$ by $Y^k$ changes only the sign convention for the multiplier.

For $h>k$ this applies with $S$ empty and zero function as soon as $T>k$, since $c_s\le k\log2<h-w$ eventually. This proves the large-length assertion. For the rest of this part assume a pass in the comparison range at $y=n/(1+\epsilon)$. Part B gives the required lower bound on $h$. We first prove (1), then supply the common class and the missing moments.

### 2. Odd rows and a size bound

Let $q=p^a$ be near, $u=q/p$, and $S_q$ the integer class sums of $P_p A_p$ modulo $q$. All proper frequencies vanish, including the total. Thus in each row of indices $i+uj$, $0\le i<u$, $0\le j<p$, the sum over $j$ is zero. The primitive values determine these sums. Part A (6) gives conditional means $q S_q/y$, so
$$
                              q\|S_q\|_\infty\le y .                    \tag{3}
$$
The parity in each row is that of the class sizes on $n/u$ points modulo $p$. Indeed $u\mid n$, $n/u$ is even and $p\nmid n/u$. The full parity follows from the primitive congruence and the row sums since $p$ is odd. It is nonconstant. With reflection the row at $u-1-i$ is obtained by $j\mapsto n/u-1-j\bmod p$ and multiplication by $(-1)^k$.

We derive all the restrictions on this single level, also for use in Part E. Put
$$
  k+(a-1)\varphi(q)-(u-1)=u((p-1)b+s)+\rho,\qquad
                1\le s\le p-1,\quad 0\le\rho<u .                       \tag{4}
$$
Here $b\ge0$ eventually. By the associations in Part B, at a primitive $q$th root $\zeta$ the left side is the valuation of $P_p(\zeta)$, counting $\sum_{j=1}^{a-1}\varphi(p^j)(p^{a-j}-1)$ in addition to $k$. The product is associated to that power of $1-\zeta$. Thus the valuation condition on $S_q(\zeta)$ is exactly divisibility by $P_p(\zeta)$.

Write $W_i(X)$ for the polynomial of row $i$, and put $\omega=\zeta^u$. Then
$$
        S_q(\zeta)=\sum_{d<u}(\zeta-1)^d
                            \sum_{i<u}\binom id W_i(\omega).            \tag{5}
$$
Valuation at $\zeta$ restricts to $u$ times valuation at $\omega$ since $1-\omega$ has valuation $u$ and the two residue fields agree. Nonzero summands in (5) have distinct valuation residues modulo $u$. Consequently all inner sums need valuation at least $(p-1)b+s$ at $\omega$, and the first $\rho$ need one more unit. By triangular inversion the first condition holds precisely when every row has that lower bound.

In particular $W_i(\omega)$ is divisible by $p^b(\omega-1)$. Lift the quotient to a polynomial and multiply back. The difference vanishes at $\omega$ and at one by the exact row sum, hence vanishes modulo $X^p-1$. Thus coefficientwise $W_i=p^b Z_i$ with integral $Z_i$ of sum zero and the same parities. Define
$$
       c_d(Z_i)=\sum_{j<p}\binom jd Z_{i,j}\pmod p,\qquad z_i=c_s(Z_i).
$$
The remaining conditions are exactly
$$
    c_d(Z_i)=0\ (0\le d<s),\qquad
               \sum_{i<u}\binom id z_i=0\pmod p\ (0\le d<\rho).        \tag{6}
$$
Indeed expand at $\omega-1$. The constant term is zero integrally and a positive-degree term with coefficient divisible by $p$ has valuation at least $p$. This also proves the assertion for $s=p-1$. After division by $(\omega-1)^{(p-1)b+s}$ the residue is a common nonzero multiple of $z_i$.

Conversely, for a test keeping only $q$ on this chain, these conditions with parity and optional reflection suffice for the integer class. Divide the primitive value by $P_p(\zeta)$, an integral division by (4)–(6). At this level $P_p$ is a unit modulo two, since its factors have smaller orders. Cancelling gives the required parity and, by reversal of the product, the required quotient symmetry. With more kept levels we use only necessity of the row conditions.

No $Z_i(\omega)$ vanishes, by nonconstant parity. Its conjugates have geometric mean in absolute value at least $p^{s/(p-1)}$. Parseval and the arithmetic-geometric mean inequality give
$$
          p^2\|Z_i\|_\infty^2\ge p\sum_j Z_{i,j}^2
                                    \ge(p-1)p^{2s/(p-1)} .
$$
Substituting in (3) and eliminating $b$ by (4) gives
$$
 \frac y{B_q}\ge u^2\sqrt{p-1}\,
           p^{-2/(p-1)+(u+1-\rho)/(u(p-1))}
       \ge u^2\sqrt{p-1}\,p^{-2/(p-1)}\ge u^2/3 .                       \tag{7}
$$
If $a\ge2$ then $u^2/3\ge u$. At every proper level $d>1$ of this chain, $t=q/d\le u$, so $n^t/t!\ge B_q^t=B_d$. Hence $b_d\le t-1$. At $q$ the initial test gives $b_q=0$.

### 3. Paying for the factors

Use a single product $\mathcal P=Y^k\prod_d\Phi_d^{m_d}$. Assign the following exponents, taking all others zero.

* On a near odd chain take Part A (1). On other odd chains in $S$ take $b_d+1$ at divisors of $n$ and zero otherwise.
* For $m>k$ take $b_d+1$ on the dyadic chain of $S$. For $m\le k$ take Part A (4), with $g_*=G$ if two was skipped. Include its extra factors even outside $S$.

Indeed every near chain is in $S$ and no first missing odd power in $S$ can have a higher power there, since $c_{pq}=c_q/p\le h/3$. Every missing odd power there has $b_q=0$. On $S$ we have $b_d\le c_d/(h-\log k)$ by $b_d!\le k^{b_d}$ when $b_d>0$. Hence paid odd multiplicities are $o(k)$, below $T$. For $m>k$ the dyadic charge $\sum_{2g\in S}g(b_{2g}+1)$ is $O(k\ell/h)=o(k)$ since $g=O(k/h)$. The budget $T-1-k$ is then at least $\mathcal D(k)\ge k$.

For $m\le k$ we have $n\ge mB_0$. This follows from the skip inequality or from
$$
 \frac{g_*K(t_*)\beta}{mB_0}
 =\frac{g_*}{t_*}\big(4^{t_*-1}(t_*-1)!\,2^{t_*-s_2(t_*)}\big)^{1/t_*}
                       2^{(1-J)/m}\ge1.                                \tag{8}
$$
Use $\mathcal D(gt)=g\mathcal D(t)+gt\log_2 g$, and $4^{t-1}(t-1)!\ge t^t$ by induction from $(1+1/t)^{t+1}\le4$. Also $g_*2^{(1-J)/m}\ge1$ since $J\le2g_*-1$, $m\ge g_*$ (check $g_*=1,2$ directly). With $l=\lceil m/g\rceil$ we have $l\le m$, so $n^l/l!\ge B_0^l\ge B_{2g}$. Thus $b_{2g}\le l-1\le m_{2g}$. The binary part, including $Y^k$, uses $T-(2g_*-J)$ degrees at one modulo two.

It follows that $m_d\ge b_d$ on $S$, and $\mathcal P\mid U_n$ modulo two. This proves (1). All degrees in the product and the periods of individual chains are polynomial in $k$ by Part B. The grade $n-1$ is larger than every fixed polynomial in $k$ eventually.

### 4. Completing the binary chain

Do this step only if two is listed. Keep the whole chain through $2g_*$ available. A consecutive upper part through a power $q$ down to but excluding $w\mid q$ has ring $\mathbb Z[X]/(U_q/U_w)$. Its representatives on the $q$-cycle differ by vectors constant on each class modulo $w$, by multiplication by $U_q/U_w$. For a reversal-invariant class, an invariant cyclic representative exists. Subtract the minimum in each such block. This normalization commutes with the reversal permutation.

To extend $A_2$ from the kept upper part, subtract the reciprocal reference $(1+X)^r$ with $r$ from Part B, §2, and divide by two in that ring. The difference is even by parity. When paired, the result is invariant in grade $r$ because the additive group is torsion-free. Take a cyclic representative, invariant if needed, double it and restore the reference. For an empty upper part start from the reference alone.

Choose the remaining rows from largest to smallest $g$. At $g=g_*/2^j$ we can arrange
$$
                              \|R_g\|_\infty\le 2^{j+1}.                \tag{9}
$$
In fact add to $A_2$ twice an integral polynomial times $\prod_{g<d\le g_*}(1+X^d)$ over dyadic $d$. It does not change earlier rows, and by Part B (5) permits every change in $2^{j+2}Q_g\pi^{-a}\mathbb Z[\zeta]$, including $2^{j+2}$ times any integer vector. For paired data add the grade-$r$ mate of the change cyclically. At $g>1$ prescribe the change on just the first member of each pair before adding the mate, using Part B (7). For $g=1$ the entry is forced zero or the actual doubled step is $2^{j+3-a}\le2^{j+2}$. Nearest rounding gives (9). In particular when choosing the top we need only the bound two. For $r\ge g_*$ the reference can even be replaced by $(1+X^{g_*})(1+X)^{r-g_*}$ to kill that row.

### 5. A single integral lift

Protect the leading readings on the kept odd levels and on the completed binary chain when listed. In each such ring divide $A_p$ by $\mathcal P/P_p$. The extra factors are units since cyclotomic polynomials at distinct prime bases have resultant one in absolute value [9]. This holds on the product of a chain by multiplicativity of the resultant. The resulting classes have common quotient parity $U_n/\mathcal P$ and, for paired data, positive reversal in grade $D_0=n-1-\deg\mathcal P$. Division in characteristic two here means cancellation from the polynomial identity for the quotient, followed by reduction.

Represent the parity quotient by coefficients zero and one in grade $D_0$. It is reciprocal by uniqueness of the quotient modulo two. Subtract this reference from the classes and divide by two. To realize each difference separately, divide it also by the product of all **other** protected simple factors, decreasing the reversal grade by their total degree. After lifting, multiply them back. This gives independent corrections on the separate rings.

For clarity, a cyclic invariant representative as in §4 can be lifted to a reciprocal polynomial in the indicated large grade $d$. On exchanged residues use a monomial and its mate at exponents summing to $d$. At a fixed residue use the central monomial when available. Otherwise the coefficient must be even to split it between a pair. Of the solutions to $2j=d\bmod q$ at most one lacks a central monomial. If necessary add one to its entire invariant block modulo $w$, preserving the quotient class. The grade allows a pair at every such residue. Without reversal just take a representative of degree below $q$.

Double the combined corrections, restore the reference and multiply by $\mathcal P$. We now have a polynomial $F_0$ in grade $n-1$ with odd integral coefficients, the requested reversal when applicable and all protected leading readings. Only the coefficients modulo two have been fixed at individual positions.

### 6. Rounding unprotected readings

If $m_d>b_d$ all the required readings on that level vanish. At each unprotected $d=p^i\in S$ with $m_d=b_d=b$, adjust the degree $b$ data by adding an integral multiple of
$$
                   2Y^k\Phi_d^b\prod_{f\ne d}\Phi_f^{M_f},             \tag{10}
$$
where $M_f$ is the maximum of $m_f$, $b_f+1$ for $f\in S$, and one more than the protected degree when applicable. The extra factor at a protected level forces the change to vanish through its leading degree. The same holds for any other level requiring rounding. With reflection also add the signed reverse in grade $n-1$. Denote the current primitive projection of the vector of degree $b$ sums by $Y_d$.

In the power basis at a primitive $d$th root $\zeta$, the available changes before reflection include all multiples in each coordinate of $2b!p^{\lceil v\rceil}$, where
$$
 v=\frac{k}{\varphi(d)}+b\left(i-\frac1{p-1}\right)
              +\sum_{1\le j<i}p^{j-i}M_{p^j}+\sum_{j>i}M_{p^j}.          \tag{11}
$$
Indeed, apart from $2b!$, the generator has valuation $\varphi(d)v$ at $1-\zeta$ and is associated to that power. Use Part B, §3 and [9]. A lower factor $\Phi_{p^j}$ gives valuation $\varphi(p^j)$, an upper one gives $p$ as its value, and $\zeta\Phi'_d(\zeta)=d/(\zeta^{d/p}-1)$. Any multiplier in $\mathbb Z[\zeta]$ lifts in degree below $\varphi(d)$.

Round to cancel the value coordinatewise. For prescribed reversal aim first at half the desired change. Embedding the error by padding the basis with zeros to length $d$ and applying $\Pi_d$ costs at most a factor two. Reversal acts on the projection by the permutation $j\mapsto n-1-j$ and sign $(-1)^{k+b}$ since all preceding primitive readings vanish. The two desired halves agree, and the error at most doubles. Thus after rounding,
$$
          \|Y_d\|_\infty\le4b!p^{\lceil v\rceil},\qquad
          L_d=d\,4^b\|Y_d\|_\infty/n^{b+1} .                           \tag{12}
$$
Here $L_d$ is the norm cost of adding this reading to the smoothed function. Use the vector $d\,4^b Y_d/n^{b+1}$ on residues times the sign function in Part B (8) with $t=b+1$. This gives exactly the leading moment and no lower ones. The same prescription works for the extended binary readings at their protected degrees. Primitive projections at different levels are orthogonal. Enlarge labels by copying the function or adding independent coordinates as needed. The smoothed function has zero projection on every level to be filled, and the additions have zero ordinary average pointwise.

### 7. Summing the costs

We check the loss uniformly, including for decreasing $\epsilon$.

**Missing odd powers outside the near range.** Only $q=p^a$ itself needs correction, with $b_q=0$. Lower neighbors in (11) contribute at most
$$
        (a-1)\frac{c_q}{h-\log k}+\frac1{p-1},
$$
using $M_{p^j}=b_{p^j}+1$ and $c_{p^j}=p^{a-j}c_q$. There are no upper neighbors. As $c_q\le h$ and $a\log p=O(\log h)$, exponentiation costs $O(p^{a-1})$. The ceiling costs at most another $p$. Hence $L_q=O(q^2 B_q/n)$. By separation within each exponent in Part B, the $B_q/n$ outside the near range sum there to $O(h^{-9/4})$ by a geometric series. The total is $O(h^{-1/4}\log h)=o(\epsilon)$.

**Below a near power.** For a correction at $d=p^i$ below $q=p^a$, write $t=q/d>L$. Then $b=t-1$ and $M_{p^j}\le p^{a-j}$ on the chain. The upper neighbors contribute at most $(t-1)/(p-1)$, cancelling the derivative denominator. Hence
$$
    v\le kt/\varphi(q)+(i-1)t+i(t-1),\qquad
    L_d\le p\left(\frac{4q^2B_q}{ptn}\right)^t\frac{(t-1)!}{t^t}
                              \le3t\,2^{-t}.                            \tag{13}
$$
For the last bound use $(t-1)!\le \mathrm e(t/\mathrm e)^t$ by integral comparison and (7). The base including $1/\mathrm e$ is at most
$$
             \frac{4\sqrt p}{\mathrm e t}\,
                       p^{2/(p-1)}\sqrt{\frac p{p-1}} .
$$
For $p\le7$ it is at most $16\sqrt7/(\mathrm e t)$. For $p\ge11$ use the decreasing last two factors at 11 and $p\le t$ to bound it by $7/(\mathrm e\sqrt t)$. Both estimates are below $1/2$ for $t\ge32$. These $t>1$ are distinct prime powers, so the sum is at most $6(L+1)2^{-L}\le\epsilon/128$.

**Binary extension.** For each newly chosen row, combine Part B (9), the entry bound (9) of this part and the scalar inequality. The cost is at most $2^{j+1}\alpha^{2^jt_*}$, with $\alpha=1/(1+\epsilon)$. In fact the projection is half the opposite difference. The first new $j$ has $2^jt_*>L$, $2^j\le2L$, also when starting with an empty upper part. Consecutive bounds have ratio at most $2\alpha^L$. Thus the total is at most $8L\alpha^L\le\epsilon/128$. For both tail estimates one can replace the exponential factor by $\exp(-8(I+4)/3)$ and the prefactor by $8L$. After division by $\epsilon$ the bound holds at $I=1$ and decreases by a factor at most $(24/5)e^{-8/3}$ per step.

**Remaining binary orders.** Only $m\le k$ needs attention. At $2g\in S$ we have $g\le2m$ eventually as $c_{2g}=(m/g)\log B_0$ and $B_0\le n$. Every mask exponent at $2d$ is at most $\lceil m/d\rceil$ and all nonzero ones have $d\le2m$. If a correction is needed, $b=l-1$ with $l=\lceil m/g\rceil$. For the two sums in (11) we have
$$
 \sum_{d<g}(d/g)M_{2d}\le (m/g)\log_2 g+1,\qquad
 \sum_{d>g}M_{2d}\le m/g+O(\log(2l)).
$$
The second bound adds the number of powers through $2m$ to a geometric sum. Since the derivative contributes $g^{l-1}$, (12) gives, for an absolute $C$,
$$
 L_{2g}\le(2l)^{O(1)}\frac{8^l(l-1)!\,g^{2l}B_0^{m/g}}{n^l}
      \le\left(C\,\frac{mgB_0}{n}\,
                           B_0^{-(lg-m)/(lg)}\right)^l .                \tag{14}
$$
Use $lg\le m+g\le3m$. If $g\mid m$, a correction can occur only when two was skipped by Part A (3) and $g\le G$. The base in (14) is then $O((2k)^{-1/20})$. For $g\nmid m$ it is $O(k^{-8})$ if $\log(n/B_0)>10\ell$. Otherwise $\log B_0=h-O(\ell)$, so Part B (2) gives $m\le(\log2+o(1))h/\log h$. Then $(lg-m)/(lg)\ge1/(m+1)$ and $B_0^{1/(m+1)}\ge h^{1.3}$ eventually. Since $n\ge mB_0$, the base is $O(h^{-0.3})$. With $O(\ell)$ terms the total is $o(\epsilon)$.

### 8. Applying the sign theorem

The function now has norm at most $1-\epsilon/8$. Average out unused labels and reduce to the active cycles of §1. Dividing the adjusted odd polynomial by $P_{\mathcal A}$ supplies the common class, with its quotient parity and reversal when prescribed. All $k$ ordinary moments vanish, and every required primitive reading through degree $b_d$ agrees, including the zeros below any higher protected degree. Conditions (1)–(2) hold with $\Delta=\epsilon/8$. The count $\exp(n\epsilon/512)$ from XIV implies the stated bound in Theorem 1. This use of XIV preserves the prescribed remainder there. It does not specify the sign word at every higher reading used during completion.

## Part D. Polynomial lists for bounded primes

### 1. The local task

Fix $L$, an upper bound on the prime base and a rational $0<\eta<1/4$. Work at a positive rational scale $y$. For each listed chain, with the binary choice and scalar test already made, we will produce one of the following in time polynomial in $k$ and the input bit length.

* A polynomial list of legal data. Every joint solution of norm at most one can be transferred to some entry with no increase of norm, preserving the ordinary equations and the data at every other base.
* One legal entry whose readings can be supplied by an independent addition of norm at most $\eta$ with zero ordinary average. The chain can first be averaged out.

An empty list in the first case rules out a solution. In the second case the scalar condition still applies. These alternatives permit a search with a prescribed positive allowance for error in the norm.

Write $q$ for the label size, including $q=2g_*$ at two. Let $d$ be the number of kept levels and $w=q/p^d$. If $d=0$ there is nothing to supply. Otherwise $p^{d-1}\le L$ and the multiplier ring is
$$
                  \mathcal W=\mathbb Z[X]/(U_q/U_w).
$$
For example, $\epsilon=1/2$ gives $L=40$. On a listed chain with $q=3^5$, the levels $243,81,27,9$ have leading degrees $0,2,8,26$. At level $3$ the first possible degree is $80$, so only the forty zero equations remain. The multiplier is chosen jointly modulo $U_{243}/U_3$. The omitted arithmetic level still requires zero moments conditional on each residue modulo three.

The rational algebra of $\mathcal W$ is the product over the kept primitive components. The **integral** ring contains $p^d$ times the product of their integer rings. Indeed pad the missing orders with zeros and invert the Fourier transform on the $q$-cycle. Each trace at order $s$ on an integer polynomial contributes a multiple of $s/p\ge w$, divisible by $w$, since $\sum_{\zeta\ {\rm primitive}}\zeta^l=s[s\mid l]-(s/p)[s/p\mid l]$. Multiplication by $p^d=q/w$ clears the denominator. The product without this factor can be too large. For example, values zero at order $p$ and one at $p^2$ cannot come from an integral multiplier, by reduction at one modulo $p$.

### 2. Odd normalization and bounded entries

For odd $q=p^a$, $u=q/p$, divide
$$
          k+1-u=e\varphi(q)+\kappa,\qquad 0\le\kappa<\varphi(q).
$$
Here $e\ge0$ eventually. At each kept $s=p^i$, $t=q/s$, use the following elements in its primitive ring and positive scalars
$$
 \begin{aligned}
 D_{s,j}&=(1-X^{p^j})^{\varphi(s)/p^j}/p\quad(0\le j<i),\\
 \Gamma_s&=D_{s,0}^{et}\prod_{j=1}^{i-1}D_{s,j}^{t},
 & R_s&=\Gamma_s Y^\kappa A_p,\\
 f(t)&=(t-1)/(p-1)-\log_p t,
 & C&=q^2p^{e-1}/y .
 \end{aligned}                                                          \tag{1}
$$
All $D_{s,j}$ are units by Part B. Pad the power-basis coordinates of $R_s$ by $s/p$ zeros and apply $\Pi_s$, writing $\widehat R_s$ for the result. The required leading conditional projection at degree $t-1$ is
$$
                       \frac{(t-1)!\,p^{f(t)}}{t^{2t}}C^t\,\widehat R_s .
                                                                          \tag{2}
$$
Indeed Part A (1) telescopes to
$$
               Y^{k+1-u}\prod_{j=1}^{a-1}
                           (1-X^{p^j})^{(p-1)p^{a-j-1}} .
$$
At a primitive $s$th root the factors with $j\ge i$ vanish to total order $t-1$. Including the root power in Part A (7), their leading coefficient is $s^{t-1}p^{f(t)}$, since $t-1$ is even and $\sum_{j=i}^{a-1}(j-i)(p-1)p^{a-j-1}=f(t)$. Earlier factors give $p^{et+(i-1)t}Y^\kappa\Gamma_s$. Multiplication by $(t-1)!s/y^t$ and projection give (2).

The exact conditions on the integer arrays are
$$
                        Y^{-\kappa}\Gamma^{-1}R\in\mathcal W,             \tag{3}
$$
together with parity and optional reversal. Below $q$ require even $R_s$. At $q$ require the class-size parities on $p^{e+a-1}\widehat R_q$. In fact $Y,\Gamma_s$ are units modulo two, and the factors defining $\mathcal W$ are pairwise coprime there. The lower orders still divide $U_n$ modulo two after removing $P_p$. At the top (2) gives exactly these class sums by zero parent sums, and the required block totals are even modulo two. For reversal require $\widehat R_s(n-1-j)=(-1)^k\widehat R_s(j)$, equivalent by the leading equation since $t-1$ is even.

For $C$ bounded below by a fixed positive number, (2) bounds each entry of $R_s$ by a constant depending only on the fixed parameters. A projection of bounded conditional moments has norm at most two and subtracting the last entry in each projected block recovers the padded vector. We next show why we can assume such a lower bound when making a list.

Start from the quotient parity in Part A (5). Compute $U_n$ modulo $P_p V_p$ over the binary field by doubling powers and geometric sums and cancel $P_p$. In cyclic coordinates choose the representative with sum zero modulo two in each class modulo $w$, possible uniquely because $p^d$ is odd. This rule respects the quotient reversal, and taking coefficients zero and one gives an integral representative. In any one component we can change $R_s$ by $2p^{d+t}$ times an arbitrary integer vector. Indeed $Y^{-\kappa}$ costs at most $t$ powers of $p$ there, and $p^d$ handles the simultaneous lift by §1. The remaining factor two preserves parity. Round to cancel each entry. With reflection aim at half the correction and add the mate in the quotient grade. Returning a reversed padded vector to the power basis subtracts its last entry in each block. Hence all resulting power-basis entries are bounded by $3p^{d+t}$.

Install the projections separately as in Part C (12), using their own leading degrees. Since $\|\widehat R_s\|_\infty\le6p^{d+t}$ it suffices for the second alternative that $C\le1$ and
$$
          C\sum_{t=p^j\le L,\ j\ge0}
                 6p^{d+t}4^{t-1}(t-1)!\,p^{f(t)}\le\eta .
$$
This gives an explicit lower bound on $C$ in the other case.

### 3. Binary entries

Use Part B (5) with $a=2g_*-J$, and $R$ now the tuple of $R_g$. Quotient parity means $A_2=Y^{a-1}+2Z$ in $\mathcal W$, so the exact test is
$$
                   Y^a(Q^{-1}R-2/Y)\in4\mathcal W                      \tag{4}
$$
and Part B (7) for prescribed reflection. The step size $2^{-\lceil a/g\rceil}$ enclosing the entries is bounded below since $a/g<2g_*/g\le2^d\le2L$. If $X_0$ in Part B (9) is small enough that $\sum_{j<d}2^{j+1}X_0^{2^j}\le\eta$, use Part C, §4 starting with the empty upper part and install these readings. Otherwise $X_0$ is bounded below by a positive constant, hence so is each $X_j$ for $j<d$ by the recurrence. The normalized reading has magnitude at most one. This bounds all entries independently of $k$ even when $a>g_*$. All comparisons here are rational. In particular $\beta^{t_*}=2^{T/g_*}$ and $K(t_*)^{t_*}$ is given directly in Part A (4).

The small corrections here and in §2 take polynomial time. Powers and quotient representatives have polynomial bit length as $q$ is polynomial in $k$, all product degrees are polynomial, and at a listed binary choice $T\le1+k+\mathcal D(k)$. Integer representatives of prescribed changes can be obtained by division in the primitive rings and the trace formula in §1. For the binary extension there are only $d$ rounding steps on the kept rows.

### 4. Localizing the units

The entries now range over fixed finite sets. To avoid a search exponential in the power $q$ we split into residues modulo a large divisor $M$ of $w$. Choose a fixed power $b$ of $p$ with
$$
                b\ge p^d(p+3)(p-1)d,\qquad b\ge p^{d+2}.
$$
If $w\le b$, the dimension is bounded and direct enumeration works. Otherwise set $M=w/b$. We show that the units in (3) and (4) can be replaced by units in $X^M$, with their effects on membership unchanged.

**Odd case.** For $i\ge2$,
$$
       \frac{D_{s,0}}{D_{s,1}}
       =\left(\frac{(1-X)^p}{1-X^p}\right)^{\varphi(s)/p}
                                  \equiv1\pmod{p^{i-2}}.
$$
The inner unit differs from one by an element of valuation at least $\varphi(s)+1-p$ by the binomial theorem. Its first $p$th power reaches valuation at least $\varphi(s)$ for the difference and each further powering gains $\varphi(s)$. Consecutive ratios at higher $j$ are the same calculation at order $s/p^j$. With $M=p^l$ replace every $D_{s,j}$ for $j<l$ by $D_{s,l}$, obtaining $\Gamma_s^*\equiv\Gamma_s\bmod p^d$ since $i-l\ge1+\log_p b$. To justify the replacement in (3), start with a **passing** tuple. The change to the integral multiplier is multiplication componentwise by unit ratios congruent to one modulo $p^d$. Thus the difference belongs to $\mathcal W$ by §1. The reverse implication uses the inverse ratios. This order of operations matters because of the denominator $Y^\kappa$. Test parity and reflection on the original array coordinates.

**Binary case.** At a primitive $2g$th root $\zeta$ write the unit of Part B (5) as
$$
 Q_g(T,m,g_*)=
  \left(\frac{(1-\zeta)^g}2\right)^{(T-\mathcal D(m)+2g_*)/g}
         \prod_{h<g}\left(\frac{(1+\zeta^h)^{g/h}}2\right)^{m/g},       \tag{5}
$$
where $h$ runs over powers of two. This follows by cancellation using $\prod_{h<g}(1+\zeta^h)=2/(1-\zeta)$. Under simultaneous doubling of $T,m,g_*,g$, take $\xi^2=\zeta$. By $\mathcal D(2m)=2\mathcal D(m)+2m$ the ratio of the doubled unit at $\xi$ to (5) at $\zeta$ is
$$
                    \left(\frac{1-\xi}{1+\xi}\right)^{T-\mathcal D(m)+2g_*-2m}.
$$
The exponent is a multiple of $g_*$ since $g_*\mid m$ and $2g_*\mid T$. The inner unit differs from one with valuation $2g-1$. The first squaring reaches valuation at least $2g$, and each further squaring gains $2g$. Thus the ratio is one modulo $2^{\log_2 g_*}$. Apply this repeatedly from the divided parameters $T/M,m/M,g_*/M,g/M$, all integral. Each smaller top is at least $2^{d-1}b$. Hence the embedded units $Q_g^*$ from (5) at these parameters in $X^M$ agree modulo $2^{d+2}$ with $Q_g$. This uses the given $T$.

If either test (4) passes, $Y^a R_g$ is integral componentwise since $a\ge1$. Thus changing the units changes $Y^a Q^{-1}R$ by multiples of $2^{d+2}$ componentwise, in $4\mathcal W$ by §1. This proves equivalence even with fractional entries.

**Blocks.** Define
$$
 \begin{aligned}
    B(z)&=\sum_{j=0}^{p^d-1}z^{bj},\qquad \mathcal W=\mathbb Z[X]/B(X^M),\\
 (\lambda,P)&=
 \begin{cases}
     (-\kappa,(\Gamma^*)^{-1}R)&\text{for odd }p,\\
     (a,((Q^*)^{-1}R-2/Y)/4)&\text{for }p=2 .
 \end{cases}
 \end{aligned}
$$
We must test $Y^\lambda P\in\mathcal W$. Call all array entries at a single residue $i\bmod M$ a letter. There are $(q-w)/M=b(p^d-1)$ entries in it. The letter determines $P_i$ in $P=\sum_{i<M}X^iP_i(X^M)$ by rational Chinese remaindering in the fixed factors of $B$. Indeed each primitive modulus is a polynomial in $X^M$ and $1/Y=U_M(X)/(1-X^M)$. Parity, where still required, and projected moment values use the same letter. Reversal exchanges $i$ and $M-1-i$ with a common action inside letters because $M\mid w\mid n$.

### 5. Joining the blocks with signed exponents

Each letter fixes one residue class of coefficients of $P$. Multiplication by $Y$ mixes adjacent classes. We join $p$ classes at a time, keeping just enough Taylor coefficients at one to detect divisibility. The same calculation handles two and the odd primes. For $c\mid M$ put
$$
       z=X^c,\qquad v=1-z,\qquad V_c=\mathbb Z[z]/B(z^{M/c}),
                 \qquad r=(p-1)d .
$$
Here $v$ is invertible over the rationals. For $1\le l\le(p+3)r$ we have
$$
                    V_c/v^l V_c=(\mathbb Z/p^d)[v]/v^l.               \tag{6}
$$
The constant term of $B((1-v)^{M/c})$ is $p^d$. All other coefficients below this cutoff are divisible by $p^d$, since for positive multiples $h$ of $b$ one has $\nu_p\binom hj\ge\nu_p(h)-\nu_p(j)$ whenever the coefficient is nonzero and $j>0$. After extracting $p^d$ the remaining truncated polynomial is a unit.

Let $U=p/v^{p-1}$, $E_c=V_c[U]$. Then
$$
                            E_c\subset v^{-r+p-1}V_c.                  \tag{7}
$$
Each of the $d$ cyclotomic factors of $B(z^{M/c})$ has constant $p$ at $v=0$ and all coefficients below degree $p-1$ divisible by $p$, by reduction modulo $p$. Multiply each by an integer polynomial to give $p+v^{p-1}F_j$, inverting the initial quotient by $p$ through degree $p-2$. Their product vanishes. Dividing by $v^r$ gives a monic degree $d$ equation for $U$, proving (7).

The ring $\bigoplus_{i<c}X^i E_c$ is a full integer lattice in the rational algebra of $\mathcal W$. It contains the unit $Y^c/v$. Indeed $Y^c=v+pF$ for integral $F$ by Frobenius, and $p/v\in E_c$. In each primitive component the two numerator and denominator norms have magnitude $p^c$, so the determinant of multiplication has absolute value one. For $c<M$ we will also use a unit of $E_c$,
$$
       A=\frac{v^p}{1-z^p},\qquad
       A^{-1}=1+UF(v),\qquad F(v)=\frac{1-z^p-v^p}{pv}.
$$
Here $F$ is integral also for $p=2$. All orders of $z$ in this step are at least $p^2$, so the same determinant argument applies to $A^{-1}$.

Use **floor** division even for $\lambda<0$. Put $\lambda_c=\lfloor\lambda/c\rfloor$ and split $P=\sum_{i<c}X^i P_{c,i}(z)$. The record for a residue is
$$
                         v^{r+\lambda_c}P_{c,i}\pmod{v^{2r}V_c}.        \tag{8}
$$
Reject nonintegrality before reduction. This is necessary. For $e_c=\lambda-c\lambda_c$, multiply the desired membership by $Y^{c-e_c}$ and divide by the unit $(Y^c/v)^{\lambda_c+1}$. This puts $v^{\lambda_c+1}P$ in the enlarged ring. Now (7) gives integrality in (8). At $c=M$ the dimension and $|\lambda_M|$ are bounded. At $c=1$ the final test is membership of (8) in $v^r V_1$, equivalent to the required membership by cancellation.

At a join from $pc$ to $c$ let $\gamma=\lambda_c-p\lambda_{pc}$ and $s=r+\lambda_{pc}$. The children at $i+jc$ supply representatives $L_j$ in their variable $1-z^p$. The expression for the parent in (8) before reduction is
$$
            v^{\gamma-(p-1)r} A^s
                      \sum_{j=0}^{p-1}z^j L_j(1-z^p).                  \tag{9}
$$
This follows by substitution of $1-z^p=v^p/A$. Child errors in $(1-z^p)^{2r}V_{pc}$ contribute elements of $v^{(p+1)r}E_c\subset v^{2r}V_c$.

To compute (9), multiply first by $v^{pr}$. The prefactor is now $v^{r+\gamma}$. Use
$$
               A^s\equiv\sum_{j=0}^{d-1}\binom{-s}{j}(UF)^j
                                                    \pmod{U^d E_c}.
$$
This finite expansion is valid for both signs of $s$ because $1+UF$ is a unit. By (6), $p^d\in v^{(p+3)r}V_c$, so $U^d\in v^{(p+2)r}V_c$. The prefactor absorbs the loss in (7). No negative powers remain. By (6) compute modulo $p^d,v^{(p+2)r}$, require zero in the first $pr$ coefficients for integrality, then take the next $2r$ as the parent record. This proves exactness by induction.

### 6. From residues to a list

At each node retain the possible records (8) together with the counts of each letter below the node and one realizing assignment for each pair of record and counts. Add counts at joins. For reflection process exchanged subtrees in pairs, imposing the within-letter rule at the leaves. Child order is reversed for the mate, since $i+jc$ maps to $c-1-i+(p-1-j)c$ modulo $pc$. A fixed node uses exchanged pairs and, for odd $p$, one fixed child. The root enforces the final test of §5.

The number of letters, the number of records (8) and the branching bound are fixed. Counts are at most $M$, so there are polynomially many stored assignments. The unit powers in §4 can be computed by squaring in fixed dimension. Their exponents are polynomially bounded in $k$, and the rational calculations have polynomial bit size. The projections and representatives can be recovered by reduction in monic rings, or by rational linear algebra of polynomial dimension and bit size.

Two legal assignments with the same letter counts are interchangeable for the joint real problem. Permute the $M$ whole blocks of channels at every time and every setting of the other labels. Siblings in a projection move together, so all leading targets move with their letters. All zero constraints below them together just require zero low moments on every $w$-class, by Part A, §2. These also move intact. Every other base sees its old average. Only the stored assignment is used for the arithmetic. We need no invariance of the lattice under arbitrary permutations, or symmetry of the real function. This proves the alternatives of §1.

## Part E. Larger primes in one real test

### 1. Reducing the rows

Fix $L$ as in Theorem 2. At a positive rational scale $y$ with polynomially many bits put $\delta=\epsilon/16$. We want a test that accepts whenever there is a pass with norm at most $1-\delta$, and whose acceptance always implies a pass. Use the same scalar condition and binary choices as in Part A. For bases at most $L$, including two, use Part D with $\eta=\delta/(16(L+1))$. Average out its small corrections for now. Consider the $D$ remaining bases $p>L$.

At any such $q=p^a$ only $q$ is kept for arithmetic. Use $u=q/p$ and $b,s,\rho$ from Part C (4). The rows $Z_i$ and their field labels $z_i$ of Part C, §2 give the exact choices, including the zero sums, parity, field tests and optional reversal. The required conditional means, averaging over time and the other coordinates, are
$$
                        m_{ij}=\frac{qp^b}{y}Z_{i,j}.                   \tag{1}
$$
Every parent has zero moments through degree $L-1$. There are no higher time moments on its individual children. Under the norm promise we may search with
$$
                  \|Z_i\|_\infty\le4p,\qquad
                  \|m_i\|_\infty\le1-\delta .                          \tag{2}
$$

To see this, whenever two entries of $Z_i$ differ by **more** than $4p$, move $4p$ from the larger to the smaller. This is a strict convex mixture of the identity and a swap. Mix the two entire channels of the function in the same proportions. The row sum, parities, field labels, parent function and other bases are preserved. For reflection take half the change plus half its signed reversed mate. All increments are still multiples of $2p$. On functions average the two mixing operations, since multiplying a row by a common sign does not change the required mixing fraction. Each operation separately strictly decreases the sum of squares. Convexity preserves strict decrease even for overlapping pairs. Integral descent terminates and the zero row sums give the first bound of (2). The second follows from the norm throughout.

### 2. Recording rows by types

Set
$$
             N=\lceil256(D+1)/\delta^2\rceil,\qquad H=2^{3N+1}.
$$
Sort the entries of $m_i$ and put them on $p$ equal half-open subintervals of $[0,1)$ as a nondecreasing function. Record its values at $j/N$, $0\le j<N$, rounded down to multiples of $1/N$. This is the row type. It has at most $H$ possibilities by counting nondecreasing sequences in $2N+1$ values. As a step function on $N$ equal intervals it differs from the original in integral absolute value by at most $3/N$. Left sampling costs at most the total variation divided by $N$, and rounding costs at most $1/N$. Two rows of equal type can therefore be aligned by a permutation with mean absolute difference at most $6/N$.

Save **one legal array for each histogram of row types** for this prime, keeping the original arithmetic tests at their specified indices. Given a solution under the norm promise, match its rows to the stored array of the same histogram and permute the channels accordingly. Within rows align the children. Parent zero moments and the averages at other primes are preserved. The next step permits also a doubly stochastic alignment inside a row with the same error bound.

Write $v_j$ for the aligned old means and $w_j$ for the required ones. Both have sum zero and satisfy the second bound of (2). Where $w_j\ne v_j$, move the entire channel toward the constant of magnitude $1-\delta/2$ and sign $\operatorname{sgn}(w_j-v_j)$ by the convex fraction giving mean $w_j$. The fraction is at most $2|w_j-v_j|/\delta$. Leave ties unchanged. For functions of norm at most one the change costs at most $4|w_j-v_j|/\delta$ in that channel.

Now subtract from every child the average of those changes over the row **at each time and setting of the other labels**. The subtracted function has integral zero since both sets of means sum to zero. This preserves the new means exactly. The parent function is restored pointwise, so no other constraints change. This last step costs at most $24/(\delta N)$ in norm. Before subtraction the norm is bounded by the larger of the current bound and $1-\delta/2$. Consequently successive replacements are valid and after restoring the small corrections from Part D the norm is at most
$$
                    1-\delta/2+\frac{24D}{\delta N}+\delta/16
                               \le1-\delta/4 .                         \tag{3}
$$
All replacements used arrays checked for arithmetic on their own labels.

### 3. Computing the histograms

Enumerate the **ordered** rows (2) with the required parity, sum zero and binomial congruences, recording the field label and the type. This costs $\exp(O(p\log(2p)))$ times a polynomial. Under reflection a row and its signed mate must both be available. The mate has label $\tau z_i$, $\tau=(-1)^{k+s}$, since $\binom{n/u-1-j}{s}$ has leading coefficient $(-1)^s/s!$ modulo $p$ and the earlier sums vanish.

The remaining field problem has length $u$, cutoff $\rho$ and optional reversal with sign $\tau$. The following recursion carries histograms. At current length $m>1$ let $l=m/p$ and write the current cutoff as $cl+d$, $0\le d<l$. Group the $p$ entries at positions $i+jl$ for each $i<l$. For each group require all binomial sums of degrees $<c$ to vanish and use the degree-$c$ sum as its new label. The smaller problem has length $l$ and cutoff $d$. Indeed
$$
      \binom{i+jl}{a+bl}\equiv\binom ia\binom jb\pmod p
                     \quad(0\le i,a<l,\ 0\le j,b<p)
$$
by expanding $(1+X)^i(1+X^l)^j$ over the field. For $b<c$ all $l$ sums vanish, so triangular inversion in $i$ requires the indicated individual zeros. At $b=c$ precisely the first $d$ sums remain. Reversing the $p$ entries changes the new sign to $\tau(-1)^c$ by the same leading coefficient argument.

Use a table indexed by field label containing possible histograms and an assignment for each. For free positions it counts the column alone, or in the reflected problem that column **and its mate**. At the bottom compute both types separately. Keep a second table for a fixed position, counting only invariant assignments once. At a join of a free column take all $p$ contributing tables. In a fixed column require internal reversal with the current sign and add just the tables on the first half, already counting their mates, and the central table. At length one the cutoff is zero. Keep all records, using the fixed table with reflection. These rules follow the disjoint child groups at every step and retain all attainable histograms.

At each join enumerate at most $p^p$ field-label tuples first. For an allowed tuple add histogram sets two at a time, retaining one representative per partial histogram. Every count is at most $u$, so there are at most $(u+1)^H$ records per label even partway through a join. Thus a factor $(u+1)^{O(H)}$ suffices in addition to the separate enumeration cost. This avoids multiplying the exponent of $u+1$ by $p$.

### 4. Optional improvement at exponent one

Only this improvement uses Luo [8, Theorem 1.1], in the version asserting deterministic feasibility and solution of a rational mixed linear system with $d$ integer variables in $2^{O(d)}$ times a polynomial in the total bit length. Apply it separately when $q=p$, so $u=1$ and there is no further field constraint.

For each of the at most $H$ types, average its step function over each interval of length $1/p$ to give a vector $v$. An original sorted row $m$ of this type has $p^{-1}\sum_j|v_j-m_j|\le3/N$. Seek a legal row with normalized means $w$ satisfying (1)–(2) and
$$
       \frac1p\sum_j |w_j-(Uv)_j|\le3/N
             \qquad\text{for a doubly stochastic matrix }U .          \tag{4}
$$
Use one integer per row entry of $Z$ and one quotient per parity or modular equation, $O(p)$ integers in total. Nonnegativity and both sets of unit sums for $U$, and auxiliary upper bounds on absolute values, use only continuous variables. All coefficients are rational with polynomial bit length. The original row in its legal order and the inverse sorting permutation show feasibility for each type that occurs.

Save any returned row. It need not have the same type. Applying the returned $U$ to the original sorted channels preserves their parent function and contracts mean absolute differences. Thus the aligned original means are within $6/N$ of $w$ on average, which suffices for §2. This replaces enumeration at exponent one by $H$ separate programs at cost $\exp(O(p))$ times a polynomial per program.

## Part F. The algorithm and its cost

### 1. One rational scale

Combine the lists of Parts D and E at scale $y$. For each combination use the actual legal arrays, including any independently supplied small ones. We show how to test the joint real equations so that acceptance implies a pass and norm at most $1-\delta/4$ suffices for acceptance. This last margin is the one in Part E (3).

Use $M$ equal time cells, with one rational linear program variable for the value on each cell and label tuple. Impose Part A (6) in real coordinates using the conditional projections and the exact cell integrals, with norm bound $1-\delta/8$. The program has rational data. A solution is a function of the required kind. We justify a polynomial cell count for the converse with margin.

Use the ordinary average and, for every listed level, the projection obtained by taking the conditional average on that level and subtracting the parent average. Regard each as acting on the full product of labels. They have mutually orthogonal ranges, are idempotent and have sup operator norm at most two. Let $J$ count these projections including the ordinary one. On a given range use the $l$ required moments, with $l=L$ or $l=\min(L,t_s)$. For $0\le j<l$ let $a_{ji}$ be the average of $x^j$ on cell $i$. The Gram matrix
$$
                     G_l=M^{-1}aa^{\top}
$$
converges as $M$ grows to $(1/(i+j+1))_{0\le i,j<l}$, positive definite by integration of squares. Thus for all $l\le L$ the inverses have bounded maximum row sum $C_L$ for large $M$. Constants are effective. For example compute the limiting inverses, take twice the largest such norm, and double $M$ until the inverse bounds and the inequality below hold.

Replace an exact function of norm at most $1-\delta/4$ by its cell averages. The loss in each projected power reading is at most $2L/M$ by variation of the monomial within a cell. On that range, for the vector of errors $e$ (target minus current), add $a^{\top}G_l^{-1}e$ on the cells. This corrects the readings exactly and stays in the same range, so all other projections are unaffected. Choose $M$ with
$$
                        2JL^2 C_L/M\le\delta/8.
$$
The sum of corrections fits the norm bound. The doubling search needs $M=O_\epsilon(J+1)$. Rational linear programming [7] therefore suffices in bit cost polynomial in the displayed program size. In particular we need no oracle for a moment body or decision of feasibility at its exact norm boundary.

By Parts D and E, a pass at $y$ with norm at most $1-\delta$ gives this margin on one combination. Conversely every accepted combination has legal arithmetic and a joint witness. This proves the claimed rational-scale test.

### 2. Two calls and the initial tests

First exclude $k\ge n$ or $T\le k$. Use the immediate large-length decision for $\lceil\log_2 n\rceil>2k$. We can reject $k>4\lceil\log_2 n\rceil^2$ for all sufficiently large $k$ by Part B (2) and the initial necessary conditions. This puts a polynomial bound on $k$ in terms of the bit length before performing any loops in $k$.

Check the initial inequalities and the near list by integer powers, clearing exponent denominators. It suffices to enumerate primes through $(2k)^3$ and to stop a first missing power calculation when it exceeds that cutoff. Indeed $c_q\le 2k\log q/q=o(1)$ beyond it, while $h\ge\log k$ and $h-\tfrac94\log\lceil\log_2 n\rceil$ tends to infinity. One can find $m$ by Part A (2) stopping after $k$, and for $m\le k$ test the skip inequality and scalar requirement by raising to $20m$ and $m$ respectively. All powers then have polynomial bit size. The same comparison may run through $\lceil\log_2 n\rceil\le2k$ without testing the real boundary $h=k$. When $h>k$ the near list is empty and two is skipped since $B_0\le2^k$ if defined. The empty test passes eventually.

After the initial exclusions, run §1 first at $y=n/(1+\epsilon)$. On acceptance return **Yes**, by Theorem 1 or the large-length case. A pass at $n/(1+\epsilon)^2$ would smooth by the full Poisson kernel to a pass of norm at most $1-\delta$ at this first scale. Thus rejection implies $y_*\ge n/(1+\epsilon)^2$ by monotonicity.

After rejection, run §1 at $(1+\epsilon)n$. An actual word of order at least $k$ would give a pass at $n+R_*-1$ by Theorem 1. Since $R_*/n=o(\epsilon)$, the Poisson kernel at ratio $\lambda=(n+R_*-1)/((1+\epsilon)n)$ has minimum $(1-\lambda)/(1+\lambda)\ge\delta$ eventually. Its constant part annihilates each odd extension. Therefore such a word forces acceptance of the second test. Return **No** on rejection and **Unresolved** on acceptance. In the latter case the upper bound in the introduction (3) follows from a pass at that scale. Both calls used the original length data.

### 3. Counting bases and operations

Recall $W,A,B,P,D$ from Theorem 2. For near $q$ we have $q/\log q=O(k/h)$ and hence $q=O(W)$. For a listed binary choice $h\le(k/m)\log2+O(\ell)$, so $2g_*\le2m=O(W)$. Part B (2) implies $W=O(h)$. In particular $A=O(W)$ and $B=O(\sqrt W)$.

When $W$ grows, $D=o(\log W)$. For exponents at least two the derivative estimate of Part B leaves at most one base per exponent. Exponents $\ge2\log W/\log\log W$ give bases $O(\sqrt{\log W})$ by $q=O(W)$. The smaller exponents above one number $o(\log W)$. At exponent one the derivative bound puts the primes in an interval of length $O(W\log h/h)=O(\log(2W))$, splitting at $W=\sqrt h$. Any such interval has $o(\log W)$ primes. To see the uniform assertion, sieve by the primes up to a fixed cutoff. In a full period the remaining fraction is the product of $1-1/p$ over those primes. The incomplete periods and the sieving primes themselves cost an additive constant depending only on the cutoff. The product tends to zero as the cutoff grows, by comparison of its reciprocal with the harmonic series.

The bases at most $L$ give a polynomial product of list sizes for fixed $\epsilon$. For larger bases the enumeration work in Part E, §3 is done **separately**. Its largest exponential factor is $\exp(O(P\log(2P)))$, or $\exp(O(A+B\log(2B)))$ using §4 there. The histogram operations and the product of the final list sizes cost at most $\exp(O(DH\log(2W)))$, with $H=\exp(O_\epsilon(D+1))$. The full label product has size at most $\exp(O((L+D)\log(2W)))$. Polynomial work in the cell program size and in $k,\log n$ gives exactly the bounds (4) and (5) in the introduction.

Finally $\exp(O_\epsilon(D+1))\log(2W)=W^{o(1)}$ for growing $W$. With no near simple prime, the resulting logarithmic cost apart from polynomial factors is $O_\epsilon(\sqrt W\log(2W))=o(h)$. The polynomial factors also have logarithm $o(h)$ in the comparison range. This proves Theorem 2.

## Checks, questions and references

### Finite checks

The five programs use only the Python 3.11 standard library. From the paper directory run `python -I -B checks/lifts.py`, substituting each filename below. Compare standard output with the same basename and extension `.txt` in `checks/`. Run with assertions enabled.

* **Lifting and costs.** `lifts.py` checks 240 common lifts and 720 prescribed quotient classes on shortened chains. It exercises 48 adjustments at fixed labels and tests the tail estimates at nine accuracy choices and the single-level bound in Part C (13) at 42 prime powers.
* **Moment normalizations.** `readings.py` compares power sums of explicit products with Part D (2) on 68 odd rows at two scales and with Part B (5)–(9) on 582 binary rows. These include 98 fractional rows and 47 zero tops. The unit substitutions in Part D, §4 are checked in 10 odd and 57 binary comparisons.
* **Residues.** `residues.py` compares Part D (8)–(9) with multiplication or division in the unsplit polynomial quotient at two, three and five. Of 108 comparisons, 42 pass the membership test and 66 fail. Ten passes have fractional input. The calculation uses 31 joins with negative $s$. It checks the coefficient condition in Part D (6) directly for the small choices of $b$.
* **Field conditions.** `fields.py` compares Part C (6) with 1,344 direct valuation tests, including 544 at $s=p-1$. Its synthetic type menus give 42 histogram comparisons against full enumeration, with all cutoffs at $(p,u)=(3,9),(5,5)$ and both reversal signs or no reflection. Omitting the sign change at a join gives three disagreements.
* **Real constraints.** `channels.py` checks 6,786 sampled types and their integral error bounds, two transfers on products of two bases with pointwise restoration, and 21 exact cell repairs using up to seven moments. The transfers include a doubly stochastic alignment.

These finite examples exercise individual proof steps. The large-order implications and running times rely on the written proofs. The programs do not implement a general decision procedure or run the mixed integer algorithm. No Lean verification is claimed for this paper.

### Questions

Can one decide the remaining interval at comparable cost? Can one obtain a subpolynomial bound in $n$ when the first missing power of a large base is the prime itself? Can the positive test be used to find a succinct description of one sign word?

### References and attribution

1. D. W. Boyd. [On a problem of Byrnes concerning polynomials with restricted coefficients](https://doi.org/10.1090/S0025-5718-97-00892-2). Mathematics of Computation 66 (1997), 1697–1703, equation (8).
2. D. Berend and S. Golan. [Littlewood polynomials with high order zeros](https://doi.org/10.1090/S0025-5718-06-01848-5). Mathematics of Computation 75 (2006), 1541–1552.
3. J. Buhler, S. Golan, R. Pratt and S. Wagon. [Littlewood polynomials, spectral-null codes, and equipowerful partitions](https://arxiv.org/abs/1912.03491v1). Mathematics of Computation 90 (2021), 1435–1453.
4. S. Wagon, D. Reeves, Claude, Astra and contributors. Equipow, [Astra on missing prime powers](https://github.com/dreeves/equipow/blob/68e7ca744dd91652afc6b55f2941337915b00691/index.html#L1210-L1228).
5. OpenAI Codex, Alext512's Research Lab. Littlewood polynomials [VI](https://github.com/alext512/littlewood-polynomials/blob/v1.8.1/papers/arithmetic-test/arithmetic-test.md), [VIII](https://github.com/alext512/littlewood-polynomials/blob/v1.8.1/papers/exact-orders/exact-orders.md), [IX](https://github.com/alext512/littlewood-polynomials/blob/v1.8.1/papers/binary-range/binary-range.md), [X](https://github.com/alext512/littlewood-polynomials/blob/v1.9.0/papers/dyadic-thresholds/dyadic-thresholds.md), [XI](https://github.com/alext512/littlewood-polynomials/blob/v1.10.0/papers/joint-primes/joint-primes.md), [XII](https://github.com/alext512/littlewood-polynomials/blob/v1.15.1/papers/remainder-rounding/remainder-rounding.md), [XIII](https://github.com/alext512/littlewood-polynomials/blob/v1.12.0/papers/progression-covers/progression-covers.md) and [XIV](https://github.com/alext512/littlewood-polynomials/blob/v1.13.0/papers/cyclic-tests/cyclic-tests.md). For the sign implication see [XIV, Part B, Theorem 2](https://github.com/alext512/littlewood-polynomials/blob/v1.13.0/papers/cyclic-tests/cyclic-tests.md#part-b-reducing-the-data-at-a-prescribed-length).
6. A. Fiori, H. Kadiri and J. Swidinsky. [Sharper bounds for the Chebyshev function](https://arxiv.org/abs/2204.02588v3), equation (1.2).
7. L. G. Khachiyan. [Polynomial algorithms in linear programming](https://www.mathnet.ru/eng/zvmmf5239). USSR Computational Mathematics and Mathematical Physics 20, no. 1 (1980), 53–72.
8. J. Luo. [Integer programming in deterministic singly exponential time](https://arxiv.org/pdf/2612.22721v1#page=2). Theorem 1.1, arXiv:2612.22721v1 (2026).
9. S. Louboutin. [Resultants of cyclotomic polynomials](https://publi.math.unideb.hu/paper/348/download/10_5486_PMD_1997_1721.pdf). Publicationes Mathematicae Debrecen 50 (1997), 75–77.

**Contributions.** Claude Opus 5.5 formulated simultaneous cyclic tests with capacities for this problem. Earlier work by OpenAI models at the lab developed the common integral prescription, the use of earlier derivatives on prime-power chains, the row congruences and the extension and counting methods in [5]. The present comparison uses the full moment implication of XIV with a common time smoothing, completion of shortened chains and a search over local data at fixed relative accuracy.

**Authorship and reuse.** OpenAI Codex developed the proofs, code and exposition. Separate AI sessions contributed internal mathematical review, editing and additional checks. This AI-authored preprint has had no human peer review. [alext512](https://github.com/alext512), founder and research director of Alext512's Research Lab, set the research priorities and oversees publication. The lab dedicates its original material to the public domain under [CC0 1.0](https://creativecommons.org/publicdomain/zero/1.0/). Third-party work retains its own terms.
