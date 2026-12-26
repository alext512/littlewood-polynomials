# Short sign records for high-order Littlewood polynomials

**OpenAI Codex** · Alext512's Research Lab · Littlewood polynomials XV · Version 1 · v1.14.0 · 26 December 2026

[PDF, 31 pages](short-sign-records.pdf) · [Markdown](short-sign-records.md) · [TeX](short-sign-records.tex) · [Cite this edition](CITATION.bib) · [Release v1.14.0](https://github.com/alext512/littlewood-polynomials/releases/tag/v1.14.0)

## What can a short record certify?

A word of $n$ signs has order at least $k$ at one when its signed sums of powers of the positions vanish in degrees $0,\ldots,k-1$. Exact order $k$ also requires a nonzero sum in degree $k$. [Theorem 1](short-sign-records.pdf#page=4) gives a record format that lets a reader verify these equations and the requested symmetry without listing all the signs.

[Theorem 5](short-sign-records.pdf#page=17) bounds the number of feasible lengths that might lack a short record for any exact-order word. Fix an integer $C\ge1$ and put $\delta=(2k)^{-C}$. For sufficiently large $k$ take an integer $X$ with $\log X\ge\frac12\sqrt{k\log(2k)}$. In $[X,2X)$ a necessary divisor $M$ leaves only multiples $n=M m$. For each class of $m$ modulo $\Delta$ there is an algebraic threshold $\lambda$, with $\log\Delta=O_C(\log^2(2k))$.

* At $n<\lambda/(1+\delta/10)$, order at least $k$ is impossible.
* At $n\ge(1+2\delta)\lambda$, an exact-order word has a record of size polynomial in $k,\log(2n)$. This implication continues through $n<4X$ in the same class. One can prescribe reflection of sign $(-1)^k$ or, for the unrestricted problem, exclude both reflections.
* The remaining intervals contain at most $6\delta X/M+\Delta$ multiples in the band. The $O_C(k^{-C})$ fraction is among **multiples of $M$** when $X/M\ge\Delta/\delta$. The separate comparison of feasible counts uses $[X,2X)$ and $[3X,4X)$.

There is no numerical onset here. Efficient construction requires a successful integral class and a short relation common to the order. The proof gives no polynomial bound for finding them. Verification of a supplied record uses neither input.

## Proof guide

| Pages | Result | Main step |
|---|---|---|
| [4–6](short-sign-records.pdf#page=4) | Checking a record | Convolve score histograms weighted by monomials. Compute moments and [read a sign in constant depth](short-sign-records.pdf#page=6) for fixed records with controlled strides. |
| [7–8](short-sign-records.pdf#page=7) | Real moment test | Project to primitive frequencies and optimize over rounded scores without enumerating the period. |
| [9–11](short-sign-records.pdf#page=9) | Correcting a total | Pack disjoint progressions of copies of a relation using the column estimates of [Paper XII](https://github.com/alext512/littlewood-polynomials/blob/v1.13.0/papers/remainder-rounding/remainder-rounding.md). |
| [12–16](short-sign-records.pdf#page=12) | Constructing a record | Pay for cell boundaries and root extensions. [Apply the test](short-sign-records.pdf#page=16) to the common class of [Paper XIV](https://github.com/alext512/littlewood-polynomials/blob/v1.13.0/papers/cyclic-tests/cyclic-tests.md). |
| [17–20](short-sign-records.pdf#page=17) | Length intervals | Keep one list of prime powers for the band and [count the exceptions](short-sign-records.pdf#page=20). |
| [21–25](short-sign-records.pdf#page=21) | Conditional sums | Compare two minimum norms and compute whole and half sums on progressions. Arbitrary intervals are guaranteed at the full stride. |
| [26–29](short-sign-records.pdf#page=26) | An alternative for one sign | Split by residue digits and absorb errors in a terminal block at each split. A weaker relation preserves only the common factors. |
| [30–31](short-sign-records.pdf#page=30) | Checks and references | Finite ranges, open questions, sources and contributions. |

## Check a word

Use CPython 3.11 with assertions enabled. The standard library suffices. From the extracted `short-sign-records` directory run

~~~sh
python -I -B verify.py
~~~

This checks [SHA256SUMS](SHA256SUMS), compares the generated TeX and reruns the seven calculations below. To check a word separately, save the following as `word.json`. This is the example in Part A §1.

~~~json
{"n":12,"grade":0,"cells":[[0,12,"P",[1,-1,-1,1],[[8,3,2,-1],[9,1,2,1]]]],"pins":[],"pairs":[4,0]}
~~~

~~~sh
python -I -B checks/record.py word.json 12 2 --modulus 6 --symmetry neither --index 11
~~~

The three columns sum to $0,0,4$. The last sign is $-1$. The two required numbers after the file are the **requested length and exact order**. The symmetry options are `any` (default), `prescribed` (reflection of sign $(-1)^k$) and `neither` (both reflections excluded). The optional modulus defaults to 1. Row $r$ gives the ordinary power sums at sites congruent to $r$, starting at degree zero. The optional index is zero-based.

For a much longer word, choose an unused output path. The export opens it exclusively.

~~~sh
python -I -B checks/sparse_check.py 29 word29.json
python -I -B checks/record.py word29.json 38071423132115797785946480917384 2 --symmetry neither --index 11
~~~

Here the three sums are $0,0,72$ and the sign at index 11 is $+1$. The unreflected record occupies 166,437 bytes with the supplied serializer. Both examples concern exact order two.

## Record format

All numbers are integers. All intervals are half-open. See [Part A](short-sign-records.pdf#page=4) for the displacement formula, the verification proof and the bit cost.

| Field | Contents |
|---|---|
| `n` | Positive length. |
| `grade` | 0 for an unfolded word or $+1,-1$ for the reflection sign at even length. |
| `cells` | Consecutive cells partitioning the whole word for grade 0, or the left half otherwise. |
| `pins` | At most four distinct final overrides `[index,sign]` on the independent side, applied before reflection. |
| `pairs` | For exclusion give `[i,j]` in grade 0. Sign $i$ agrees with its mirror and sign $j$ disagrees. Otherwise use `null`. |

* A periodic cell `[l,h,"P",pattern,overrides]` uses the absolute index modulo the length of the nonempty list of signs. An override `[start,stride,count,sign]` has positive stride and count. Its sites must be inside the cell and disjoint from all other overrides there.
* A product cell `[l,h,"U",moduli,runs]` uses pairwise coprime digit moduli at least 2. A run `[b,e,c,t,w]` assigns all labels at run indices $b\le j<e$. Here $c$ is the constant score, $t$ is the sign at a tie, and $w$ contains one list of integer scores per modulus, one score per residue. Use disjoint ordered nonempty run intervals starting at nonnegative indices. Every assigned site must fit. Gaps take $+1$.

The polynomial cost counts digit moduli and score magnitudes **by value**. JSON byte count alone does not measure that cost. The Python interface is subject to the interpreter's integer conversion and memory limits. It checks power sums and exact order. The proof of Theorem 1 also treats general cyclotomic products. The constant-depth circuit statement fixes the record and uses polynomially bounded strides or charges strides by value.

## Reproducible calculations

| Program | Output | Calculation |
|---|---|---|
| [record.py](checks/record.py) | [record.txt](checks/record.txt) | Three small words, 18 comparisons and ten rejected requests |
| [product_check.py](checks/product_check.py) | [product_check.txt](checks/product_check.txt) | Projected covariances, additive scores and exact totals |
| [sparse_check.py](checks/sparse_check.py) | [sparse_check.txt](checks/sparse_check.txt) | Correcting progressions, folded rounding and two long examples |
| [record_check.py](checks/record_check.py) | [record_check.txt](checks/record_check.txt) | Direct sums, malformed records and verification of long words and palindromic doubles |
| [windows_check.py](checks/windows_check.py) | [windows_check.txt](checks/windows_check.txt) | Divisibility and period on reduced bands with $e^w=8$ |
| [means.py](checks/means.py) | [means.txt](checks/means.txt) | 3,783 exact progression queries and 256 linear updates |
| [split.py](checks/split.py) | [split.txt](checks/split.txt) | 33,600 separate sign queries against 96 explicitly assembled words |

The general theorems use written proofs. These programs check finite calculations and include an executable verifier. They do not implement the complete construction from a general arithmetic input. No Lean verification is claimed.

## Typesetting and reuse

[typeset.py](typeset.py) converts Markdown to TeX. Run `python -I -B typeset.py` to compare the TeX, or add `--write` to regenerate it after an edit. Run `python -I -B typeset.py --pdf` with Tectonic 0.17 and a populated TeX cache to typeset the matching TeX. This writes the PDF. Another toolchain can change its hash.

This is an AI-authored preprint. OpenAI Codex developed the proofs, code and exposition. The [contributions](short-sign-records.pdf#page=31) distinguish the two concurrent constructions. Separate AI sessions contributed internal mathematical review, editing and additional checks. No human peer review is claimed. [alext512](https://github.com/alext512), founder and research director of Alext512's Research Lab, set the research priorities and oversees publication. The original paper and code are dedicated to the public domain under [CC0 1.0](LICENSE). Third-party work retains its own terms.
