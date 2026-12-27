# From the formal calculations to bit costs

[Theorems and hypotheses](GUIDE.md) · [Paper](../remainder-rounding.pdf) · [Verification](README.md)

A sign query specifies a position below $n$. The output is the sign at that position of a single word determined by the input data and mode. Initialization counts even on the first query. Intermediate tables can be shared **within** a query. There is no assumption of state retained from earlier calls.

The proof has two levels. Lean supplies mathematical functions, correctness for exact inputs, and bounds on resources such as integer sizes, stored entries, calls and lengths of solver requests. The bit-time conclusions in the paper also use implementation facts. The reference definitions include finite search. Running those definitions by direct evaluation need not achieve the stated times.

## What is charged

| Part | Formal quantities | Bit interpretation |
|---|---|---|
| A §5 | [`XII.Binary.implementation`](XII/IntegerResult.lean) bounds the representation of the integer calculation for each bounded candidate | Polynomial storage for the indicated arithmetic data. The real feasibility program and the search for the candidate are separate. |
| C | [`SignReserve.full_schedule`](SignReserve/Work.lean) and [`Requests.reserve`](LocalXII/RequestC.lean) account for the finite construction and solver exchanges | Polynomial in $d,n$ with $L$ supplied |
| D §4 | [`Reader.rational_site`](LocalXII/ImageBudget.lean) and [`Requests.part_d_total`](LocalXII/RequestComplete.lean) bound the local computation. [`Reader.full_word`](LocalXII/FullRun.lean) and [`Requests.full_solve`](LocalXII/RequestD.lean) treat a full solve. | For one sign, polynomial in $D,\lceil1/\delta\rceil,\log(2n)$ and input and query sizes. Include the cost of obtaining the replies. For a full word, polynomial in $D,n$ and input size. |
| E | [`Reader.partE`](LocalXII/ImageAcceptance.lean) and [`Requests.part_e_total`](LocalXII/RequestJoin.lean) include both extension plans and the selected local block | Polynomial in $d+\log(2n)$ with the supplied relation. The [two other inputs](LocalXII/ImageUniform.lean) give the distinct bounds in the guide. |

### Integer arithmetic in A

For $F$ of degree $d$ the real image bounds each remainder coefficient by $M=nC(n)$ with $C$ from A §2 and $r=\deg(YF)$. Use $d$ digits in base $2M+1$ for each of the monic modulus below its leading term and a trial remainder. The reflected center has first half positive and second half of sign $(-1)^k$. [`Binary.power_spec`](XII/BinaryPower.lean) evaluates a power and a geometric sum by doubling. The folded columns satisfy the same monic recurrence in both orientations. The integer test checks the required moments and symmetry, then [reduces the congruence](XII/BinaryRows.lean) to a binary system. The equivalence still includes membership in the **one** real image.

The [workspace](XII/TraceWidth.lean) includes intermediate products and subtotals. With $b=2048\cdot16k^2\log n$ the bound on bits in [`implementation`](XII/IntegerResult.lean) is

$$
128(16k^2+1)^2(b+1)(5b+9)+(16k^2+1)^3.
$$

This is an injection into a finite storage space for the described tables and elimination stages. It does not bound the time of a search over all possible digit strings.

### Deterministic choices in C

The two solver interfaces are exact feasibility for linear equalities with specified variables in $[-1,1]$, and integer determinant evaluation. [The reference routines](SignReserve/Reference.lean) establish that such functions exist. [`substitutes`](SignReserve/FromData.lean) shows that exact replacements give the same correcting sites and word. Agreement does not require independent optimizers to return the same vertex.

Feasibility answers are Boolean. Process a fixed list of trials, keeping each additional equality that remains feasible. The trials set bounded variables to endpoints and free variables to zero. A remaining direction of freedom would permit one more such equality. [Independence](SignReserve/PinRank.lean) then makes the Gram system invertible, so [recovery](SignReserve/Recover.lean) uses integer determinants. The same rule handles the monic design tests and exterior solve. A vertex has at most $r$ interior coordinates. Rounding them gives the light half-discrepancy used in Theorem 3.

Tabulate the columns once. The [volume search](SignReserve/Search.lean) starts at a determinant of absolute value one. Each accepted exchange more than doubles the absolute value, and the height bound limits the number of such exchanges. For each scale the shifted construction represents an original term on a short block by determinants, rounds the coordinates and takes differences of neighboring packets. The disjoint copies supplied by the [placement](SignReserve/Install.lean) turn these differences into signs. This arithmetic and the search for positions have their own schedule in C. The exchange bound for an LP alone would not account for them.

### Prefixes and extensions in D and E

In D the inputs include the class at $B$ and rational $1-\delta=a/q$. [The binary system](LocalXII/EquationsD.lean) uses the first $\deg I$ columns and the appropriate center at $I$. If $I=1$ the system is empty. The [plan](LocalXII/ImageSchedule.lean) records at most $D$ increments. To evaluate the prefix of a correction, use binary geometric sums, short shifts, traces and a complementary prefix for reversal. [The size bounds](LocalXII/BinarySize.lean) and [arithmetic counts](LocalXII/ReadAccount.lean) apply to intermediate entries, including common denominators. A query uses only one block. The input bound must include the rational slack data, the integer remainder and the full prefix. Increase it as needed for the two requested cuts. The input assumption is an exact callback for the same $W$ at every cut.

A full solve can instead produce its own representative and tabulate its prefixes. Then use at most $n$ local budgets. The size condition in D bounds $1/\delta$ by a polynomial in $n$. The discrepancy is measured against the solution actually tabulated.

E constructs the first plan at a product depending on $n,k$. The [finite tests](LocalXII/ScanB.lean) use integer comparisons, including the boundary case of equality. For the second plan the first correction supplies the needed prefix data. The degree parameter is $\max\{4((2k)^6)^3,d\}$. Because $d\ge k+1$, this is polynomial in $d$. For the nonuniform version, the string is input and can be [checked directly](LocalXII/AdviceDecide.lean). The uniform version pays for the [Vandermonde table](LocalXII/DecodeCount.lean) across all $u^u$ candidate exponents, where $u$ is least with $\binom u2\ge k+1$.

## How to interpret the solver bounds

The [request lengths](LocalXII/RequestLength.lean) charge for dimensions, bounded-variable flags and signed integer entries, including the right side. The [solver count](LocalXII/RequestBill.lean) includes repeated feasibility requests and determinants for recovery. The [extension count](LocalXII/RequestTicket.lean) includes denominator and replaced-column determinants. The combined theorems allow every cost function $\tau$ with $\tau(j)\le j^a$ for a fixed natural $a$ and message length $j$. [One solve](LocalXII/RequestBound.lean) costs at most $(e+2)^{7a+3}$ when its linear system budget is at most $e$. The [whole suite for one block](LocalXII/RequestSuite.lean) costs at most $(e+2)^{7a+7}$ when the decoder budget is at most $e$. The [extension schedule](LocalXII/RequestSchedule.lean) also gives a polynomial bound for each fixed $a$. Taking the identity function counts message length. A fixed multiplicative constant can be restored afterward. Tables, coefficient precision and other arithmetic are handled separately.

For the bit argument use deterministic polynomial-time rational linear feasibility and integer determinants, with polynomial-bit arithmetic as in [references 10–11](../remainder-rounding.pdf#page=30). Store shared tables once, use exact comparisons, and reduce power-basis products by the monic modulus at each step. The proved height and dimension bounds then control the sizes of the arrays and the bit cost of each recorded arithmetic operation. The formalization does not certify the running time of a compiled solver, a memory allocator, or a particular bit-machine implementation. No solver performance hypothesis is needed to deduce the mathematical existence of the sign words.
