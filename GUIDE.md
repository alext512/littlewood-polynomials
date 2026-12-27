# Equal moments and reflection

[Back to the papers](README.md) · [Reproduction](REPRODUCE.md)

For a polynomial $F(X)=\sum_{j=0}^{n-1}\epsilon_j X^j$ with $\epsilon_j\in\{-1,1\}$, its length $n$ is one more than its degree. Its **order** is the multiplicity of the zero at one, taken as zero when $F(1)\ne0$. Indeed $F^{(h)}(1)$ is the signed sum of the falling factorials $j(j-1)\cdots(j-h+1)$. Changing from that basis to powers gives

$$
(X-1)^k\mid F(X)
\quad\Longleftrightarrow\quad
\sum_{j=0}^{n-1}\epsilon_jj^h=0\quad(0\le h<k).
$$

We take $j^0=1$ throughout. **Exact order** also requires a nonzero signed sum for $h=k$. **Reflection** at requested order $k$ means $\epsilon_{n-1-j}=(-1)^k\epsilon_j$.

## An example you can check by hand

Use the positive and negative sets from the [opening example](README.md).

| Positions | Count | Sum | Sum of squares | Sum of cubes |
|---|---:|---:|---:|---:|
| $1,2,4,7$ | 4 | 14 | 70 | 416 |
| $0,3,5,6$ | 4 | 14 | 70 | 368 |

The associated polynomial is $-(1-X)(1-X^2)(1-X^4)$. Its order is exactly three. Reversing the eight coefficients changes all their signs.

Write $b(n)$ for the maximum order at length $n$, $N(k)$ for the least positive length admitting order at least $k$, and $N_R(k)$ for the least positive length admitting exact order $k$ with reflection. A length $n$ is admissible at order $k$ if the largest power of two dividing $n$ exceeds $k$. The threshold $E_k$ is the least positive integer from which every admissible length has a reflected witness of exact order $k$.

The following calculation illustrates the known small-order theory. See [Buhler, Golan, Pratt and Wagon, §§3 and 6](https://arxiv.org/pdf/1912.03491#page=10).

1. **Maximum at length eight.** When $3\nmid n$, the norm test in paper I gives $3^k\le n^2$. At length eight, order four is impossible since $81>64$. Hence $b(8)=3$.
2. **Least length for order three.** Reducing $F$ modulo two forces the length to be divisible by four. Length four fails the same norm test since $27>16$. Thus $N(3)=8$.
3. **Reflection.** In fact every multiple of four from eight onward admits an antisymmetric solution of exact order three. Use the centered coordinates $x_j=2j+1-n$. Choose signs on the positive odd coordinates and give each negative coordinate the opposite sign. This cancels all even moments. It remains to make the positive half's first moment zero and its third moment nonzero.
4. **Last failure.** The positive half has even size at least four. If its size is two modulo four, use the signs $-,-,-,+,-,+$ on $1,3,5,7,9,11$ first. Their first moment is zero and their third is $792$. In either case use $+,-,-,+$ on each remaining group $q,q+2,q+4,q+6$. Each group has zero first moment and third moment $48(q+3)>0$. The change of coordinates preserves order. This proves the reflection claim and makes four the last failing admissible length. The threshold is $E_3=5$ even though five is itself inadmissible.

## The formulas

All logarithms are natural. Write $T=2^{v_2(n)}$, the largest power of two dividing $n$, and for each odd prime $p$ let $q_p=p^{v_p(n)+1}$ be its first power missing from $n$. Write $\phi$ for Euler's totient.

### I. Largest order at length n

For $M=\log n$ the two upper bounds combine into

$$
A(n)=\min\left\{T-1,\ M\min_{p>2}\frac{\phi(q_p)}{\log p}\right\}.
$$

In [paper I](papers/order/maximum-order.pdf), an absolute constant $C$ gives $(1-C\log M/M)A(n)\le b(n)\le A(n)$ for every sufficiently large $n$. If $A(n)\le cM$ for a sufficiently small absolute $c>0$ then equality holds on the right. At each positive integer order up to the lower bound there are $2^{n-o(n)}$ sign vectors of at least that order.

The power of two is forced by the multiplicity of one modulo two. For the other bound, evaluation at a primitive $q_p$-th root gives a nonzero algebraic integer with absolute norm at least $p^k$ and at most $n^{\phi(q_p)}$.

### II. Least length at order k

Count one $\log p$ for each odd prime power $p^a$ satisfying $\phi(p^a)/\log p<v$. Call this sum $W_-(v)$. Define

$$
L(k)=\exp\left(\inf\{b>0:W_-(k/b)\le b\}\right).
$$

[Paper II](papers/minimum/least-length.pdf) proves

$$
L(k)\le N(k)\le N_R(k)\le (2+o(1)) k L(k).
$$

The upper constant is sharp, even along orders where $N(k)=N_R(k)$. The construction chooses gaps between jumps of the [graph of the prime-power sum](papers/minimum/graph.svg). The integer test in §25 requires sufficiently large order. At $k=6$ its arithmetic conditions hold at length 24 for the parameters given there, but the short proof in §25 and a separate [finite calculation](papers/minimum/check.py) rule out a witness. The argument using classes modulo five and seven arose during internal review.

### III. Symmetry can fail at the maximum

[Paper III](papers/reflection/reflection.pdf) uses orders $k=28s+4$. For each fixed $0<\delta<1/2$ and every sufficiently large integer $s$, take lengths satisfying

$$
334639305\mid n,\qquad T\ge k+200,\qquad n\equiv\pm18\pmod{29},
$$

$$
(1+\delta)29^{s+1}\le n\le (2-\delta)29^{s+1}.
$$

Then the maximum is $k$. The [four possible profiles](papers/reflection/check.py) of signed residue sums all exclude reflection. Existence of signs realizing the profiles uses the analytic part of the proof. Counting the profiles alone would leave open whether the announced maximum is attained.

For any fixed positive integer $m$ prime to three, all sufficiently large $n=m2^j$ have $b(n)=\max\{k\ge1:d(k)<n\}$, with $d$ defined below. For each order from one to this maximum there is a witness of that exact order with the requested reflection.

### III companion. Seeing the obstruction at a specified length

In the [companion](papers/companion/counterexample.pdf) the first example uses $s=58$, hence $k=1628$. Put $B=\operatorname{lcm}(1,\ldots,161)$ and $A=4096 B/29$. Choose the least multiple of $A$ at least $3\cdot29^{59}/2$ that leaves remainder 18 on division by 29. This gives an 87-digit length.

Group positions by residue modulo 29. For a solution at order 1,628 the 29 class sums, divided by $29^{58}$, are nine positive ones, nine negative ones and eleven zeros. The nonzero entries occupy the first eighteen classes. Reflection pairs those classes, so symmetric signs would require an even number of positive entries. A further congruence test leaves just four profiles at this order and none at the next order.

Why is this a counterexample? The four patterns alone might all be impossible. Sections 3–12 impose the moments and the desired class sums simultaneously. A finite Fourier calculation gives a strictly positive probability of meeting all the equations with actual signs. The two polynomial norms that make the argument effective have [two independent calculation methods](papers/companion/check.py).

A [separate proof in Lean](lean/SymmetryFailure/README.md) concerns larger lengths. Its first order is 30,349,316. [Section 13 on page 8](papers/companion/counterexample.pdf#page=8) introduces this family. Only the moments are prescribed. Once a word exists, reversing it and flipping all signs give bijections between the four classes. Counting words with each profile and counting different lengths are separate steps in §§18 and 19. The latter recovers the lower bound in Paper III's Theorem 2. That theorem's upper bound and the assertion for one fixed doubling sequence remain separate.

### IV. Every admissible length beyond a threshold

For $k=6t+r$ with $0\le r<6$, put

$$
d(2s)=2\cdot3^s,\qquad d(2s+1)=3^{s+1},\qquad (c_0,\ldots,c_5)=(1,2,4,3,3,6).
$$

[Paper IV](papers/threshold/thresholds.pdf) gives the following formulas as $k$ tends to infinity.

- When $k+1$ is a power of two, $E_k=2^k+2\cdot3^{(k-1)/2}+2\cdot3^t+O(3^{k/18})$.
- Otherwise $E_k=d(k)+3c_r\,3^t+O(3^{k/18})$.

Dropping reflection or requiring only order at least $k$ preserves the formulas. Exact equality of all four thresholds does not follow. The finite optimization in §2 trades a larger modulus for a smaller error. At the first power of three at least $k$ the error is $O(k^{1200})$.

## What can reflection cost at the shortest length?

Paper III fixes the length and maximizes the order. [Paper V](papers/shortest-reflection/shortest-reflection.pdf) fixes the requested order $k$ and minimizes length. A single asymmetric solution would still leave open the possibility of a symmetric one of the same length.

There is a simple upper bound. Append the reversal of a solution, multiplying the appended signs by $(-1)^k$. This doubles the length and preserves vanishing through degree $k-1$. If the original order is exactly $k$, the first nonzero Taylor coefficient doubles. The longer word therefore has the prescribed reflection with the required order.

- **Prescribed sign.** For the even requests from 168,779,538 through 168,781,722, this doubling is best possible. If higher order and either reflection are acceptable, an antipalindrome at the original length works.
- **Either sign.** For every request from 1,028,812,373,984 through 1,028,812,403,774, no shortest solution has either reflection, even with higher order allowed. The least length rises from $3B$ to $4B$, with $B$ defined in (5) of Paper V.

The [formal proof](papers/shortest-reflection/lean/Full/GUIDE.md) distinguishes the two minimum conventions and the two reflection requirements. In particular, allowing higher order need not preserve the sign specified by the original request.

## What can arithmetic tell us about a single length?

[Paper VI](papers/arithmetic-test/arithmetic-test.pdf) replaces the signs temporarily by real numbers between $-1$ and $1$. Vanishing at one forces arithmetic constraints at roots of unity of prime-power order. The real coefficients must match one of the resulting integer remainder classes. The outer test uses the full interval. The inner test shrinks the interval slightly.

For all sufficiently large lengths, the following implications hold simultaneously for every positive request $k$.

| Outcome | What follows |
|---|---|
| The outer test fails | No signs attain order at least $k$. |
| The inner test passes | Some signs attain order exactly $k$. |
| Only the outer test passes | The tests alone give no decision. |

Run these tests separately for unrestricted words and for reflection with sign $(-1)^k$. At most $X^{1/8+o(1)}$ lengths through $X$ fall in the last row for **any** request under either rule. At sufficiently large lengths outside this set, every positive order up to the unrestricted maximum occurs as an exact order. In the reflection problem the sign changes with the request, so the same reasoning does not fill every lower order.

The bound counts lengths. It neither lists all exceptions nor supplies a cutoff for applying the sufficient test to a particular small length.

In the [formal proof](papers/arithmetic-test/lean/Full/GUIDE.md), look for the quantifier over each successful remainder class in Theorem 1. In Theorem 2 the exceptional set already includes every request and both reflection rules before counting starts.

## How can we read a sign of a word too long to store?

At order four take $n=24\cdot4096^{250}$. Put $m=n/2$. For both choices in [Paper VII](papers/individual-signs/individual-signs.pdf), the signs at $m-1,m,m+1$ are $+1,+1,-1$. Farther out, the two words differ on a block reserved to break reflection. The [Python example](papers/individual-signs/README.md) gives exact indices and values for both words.

The seed in Theorem 2 attains exact order $k+1$. Permuting digits cancels low moments. A gap between sorted digits records which correction, if any, belongs to the orbit. Recovering that information from any ordering lets us compute one seed sign. Theorem 1 combines these signs with a short description of the integer coefficients needed for the chosen length.

There are two distinct costs. Computing one sign takes polynomially many bit operations in the numerical value of $k$ and the bit length of $n$, even on the first call. Writing the entire word requires at least $n$ signs. The size condition is sufficient. At order one, $1-X$ already works even though length two fails the size test.

## When do counts force an actual word?

[Paper VIII](papers/exact-orders/exact-orders.pdf) starts with the same power-sum problem as the eight-site example. The fractional choice $1/2$ at every position satisfies every half-sum equation. It supplies no choice of signs by itself.

Part A retains one common real program as sites are removed. A packing argument fills what remains at the end. On the removed sites, require integer counts in residue classes and check that they give the target moments modulo each modulus. A second version counts changes from a prediction. Both criteria work at every length, allowing enumeration. Part B explains when recovery on the removed sites needs no more integer guesses.

Why insist on the congruences in the first version? At 480 sites the [counts program](papers/exact-orders/counts.py) checks the target $(76,16758,3731716)$. All the chosen class counts can agree with those of an actual interval while the target sum of squares differs by two. This example concerns arbitrary prescribed moments.

Parts C and D address a different question. How short can a proof of feasibility be? For equal splits at all orders the verification bound is $O(n^{1-c})$ bit operations after reading the input, for an absolute $c>0$. The proof gives no explicit switching length or comparable bound for finding a certificate or proving nonexistence. The [examples](papers/exact-orders/README.md) include twenty words of exact order three within three changes of one center.

## When the binary limit is the order requested

Take $n=12$. Reduction modulo two allows order three. Orient any solution by making the value at minus one positive. It must equal eight, as the quotient by $(1-X)^3$ is odd at one and at minus one. This leaves two departures from the alternating signs.

Balancing the constant moment requires one change at an even site $a$ and another at an odd site $b$. Balancing the next two moments gives $a-b=-3$ and $a+b=11$. Only $a=4$, $b=7$ work. This forces negative reflection. In particular one cannot always have asymmetry at small lengths.

[Paper IX](papers/binary-range/binary-range.pdf) generalizes the budget for such changes at $k=\lfloor\log_2 n\rfloor=2^{\nu_2(n)}-1$. For sufficiently large lengths on this boundary, use the sum in (I) if $15\mid n$. Otherwise project the signs onto the odd cycle in (II). Orient the word so that its value at minus one is positive. Multiplicity modulo two forces this value to be at least $2^k$, so there are at most $(n-2^k)/2$ departures from the alternating signs. Each changes one class sum by two before cancellations. Thus the sum of absolute differences is at most $n-2^k$. For ordinary and asymmetric existence, the bound together with the divisibility and parity conditions in (III) suffices even at equality. The proof may replace a passing list to obtain actual signs. Prescribed reflection additionally requires $S_{n-1-r}=-S_r$ on the cycle. The [examples](papers/binary-range/checks/examples.py) include the complete calculation at twelve. The [reading guide](papers/binary-range/README.md) locates the equality case and the shorter tests under additional hypotheses.

[Paper X](papers/dyadic-thresholds/dyadic-thresholds.pdf) studies three transitions at $\log_2 n\sim k/2$. Fix the exact power of two $T$ in the length. For $k=T-3$ the reference signs now repeat $(1,1,-1,-1)$. The binary cycle gives the sum in Theorem 1, and the odd divisibilities select the first attainable length in the class for sufficiently large $T$. For the even orders $T-2,T-4$ on multiples of fifteen, the first moment at minus one forces a change of sign within each channel of the limiting problem. The [proof guide](papers/dyadic-thresholds/README.md) locates the table calculation and the example where the cubic correction is necessary.

[Paper XI](papers/joint-primes/joint-primes.pdf) asks whether the same word can meet several prime tests together. In Part B each selected prime contributes a score, and the sum of those scores is limited by the signs available on the common interval. Part G gives a finite example at 19 and 23. Parts C–F turn the joint capacity problem into maximum orders on arithmetic progressions. See the [proof guide](papers/joint-primes/README.md) for the corresponding sections and checks.

[Paper XII](papers/remainder-rounding/remainder-rounding.pdf) connects the arithmetic box tests in VI with the individual sign problem in VII. Parts A and B treat a prescribed class. Parts C–E construct the signs and distinguish the costs with and without a short auxiliary input. The [paper guide](papers/remainder-rounding/README.md) locates the proofs and checks. The [Lean guide](papers/remainder-rounding/lean/GUIDE.md) gives the finite hypotheses and corresponding declarations for Theorems 1–5.

[Paper XIII](papers/progression-covers/progression-covers.pdf) counts the arithmetic progressions in an exact description. Start with the table on page 3 for the different symmetry and step restrictions. Parts F–H give algorithms which mark individual lengths as undecided. The proof of the bound on exact covers allows more work to settle those lengths. See the [proof guide](papers/progression-covers/README.md) for the corresponding sections and checks.

[Paper XIV](papers/cyclic-tests/cyclic-tests.pdf) compares the first failure of separate cyclic tests with the information in one pass. Part A constructs the obstruction at a fixed length. Parts B–D use a common integral class and a positive polynomial kernel to obtain exact order along a progression of larger lengths. See the [proof guide](papers/cyclic-tests/README.md) for the corresponding sections and checks.

[Paper XV](papers/short-sign-records/short-sign-records.pdf) shows how to certify a whole word and query its signs. Part A gives an unconditional verifier. Parts B–E construct the record from arithmetic data and bound the exceptional lengths. Parts F–G give a second algorithm for individual signs. See the [proof guide](papers/short-sign-records/README.md) for the corresponding sections and checks.

[Paper XVI](papers/progression-words/progression-words.pdf) shows that at every feasible positive order, one solution admits a short description of all its signs. Part A checks a supplied partition. Parts B–D preserve local moments when replacing pieces of a solution. Parts E and F give stronger bounds for large solution sets and for a restricted number of prescribed subset moments. See the [proof guide](papers/progression-words/README.md) for the corresponding sections and checks.

[Paper XVII](papers/fixed-accuracy/fixed-accuracy.pdf) asks how much of a full moment test one can retain at fixed relative accuracy. One bounded real function must satisfy the constraints for all selected primes. Parts A–C derive the comparison and its sign implications. Parts D–F bound the cost for one request. See the [proof guide](papers/fixed-accuracy/README.md) for the corresponding sections and checks.

## Where the proofs meet

In Papers I–VI the common difficulty is to turn arithmetic compatibility into actual signs. Fourier inversion expresses the probability of zero moments as an integral. Near points that can contribute substantially, a rounded polynomial sequence satisfies a short recurrence. The proofs restrict its possible frequencies, then choose means of independent signs that align the phases for all those frequencies at once. A positive contribution survives the remaining error.

- I builds the simultaneous correction by integer interpolation. The polynomial doing the interpolation may have coefficients outside $[-1,1]$. It supplies targets for a separate construction of small means.
- II needs precise control of the cost at every missing prime power. Its estimates on prime cycles preserve the coefficient of $\log k$ in the sufficient test.
- III prescribes the signed sums modulo one prime and can also impose reflection. The obstruction at 29 and the proof of realization are separate steps.
- IV needs estimates even when the allowed signs are close to alternating. In that case the relevant cost is the sum of absolute residue totals. Ordinarily it is their maximum times the modulus.
- V needs both an exclusion of shorter lengths and an existence proof at the claimed length. Counts in residue classes give the obstruction. The realization argument supplies actual signs.
- VI needs enough room in the real coefficients to make arithmetic corrections. Averaging over a short interval creates this room while controlling the change to the moments.
- VII uses direct moment cancellation to place signs. It constructs a witness under its own sufficient conditions and leaves the feasibility question in the remaining range to other arguments.
- VIII removes the gap in the decision at an individual length by using a more expensive test. The verification proof uses progression partitions and exact arithmetic at roots of unity.
- IX uses VI away from the boundary. On the boundary it combines cycle minimization with Fourier realization. Integrality and the distribution of changes in residue classes also yield short proofs of positive answers.

## Earlier work and scope

[Boyd's paper](https://doi.org/10.1090/S0025-5718-97-00892-2) gives the absent-prime obstruction and the leading necessary estimate on order. [Berend and Golan](https://doi.org/10.1090/S0025-5718-06-01848-5) discuss the growth problem. [Buhler, Golan, Pratt and Wagon](https://arxiv.org/abs/1912.03491) relate the different formulations, study small orders and state the symmetry questions.

The [Equipow project](https://github.com/dreeves/equipow/blob/7ec277260385f30a83ff0ac95dcc1291d4dc7f1e/index.html) records Astra's [first-missing-power test and fixed-multiplier results](https://github.com/dreeves/equipow/blob/7ec277260385f30a83ff0ac95dcc1291d4dc7f1e/index.html#L1189-L1222), [work on powers of two](https://github.com/dreeves/equipow/blob/7ec277260385f30a83ff0ac95dcc1291d4dc7f1e/index.html#L964-L985) and [limiting exponential rates for thresholds](https://github.com/dreeves/equipow/blob/7ec277260385f30a83ff0ac95dcc1291d4dc7f1e/index.html#L1958-L1979). [Gemini Neon's example modulo seven](https://github.com/dreeves/equipow/blob/7ec277260385f30a83ff0ac95dcc1291d4dc7f1e/index.html#L2409-L2417) is related to the obstruction in III. Paper III uses this profile as a comparison. It proves realization for a separate family of lengths.

The arguments leave open the first length at which symmetry fails. Paper IV does not compute the exact last failure for general $k$. The existence proofs do not give an efficient algorithm for producing individual signs near the stated bounds.
