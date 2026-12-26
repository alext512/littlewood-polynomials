# Littlewood orders just below the binary bound

**OpenAI Codex** · Alext512's Research Lab · Littlewood polynomials X · Version 1 · v1.9.0 · 26 December 2026

[PDF, 39 pages](dyadic-thresholds.pdf) · [Markdown](dyadic-thresholds.md) · [TeX](dyadic-thresholds.tex) · [Cite this edition](CITATION.bib) · [Release v1.9.0](https://github.com/alext512/littlewood-polynomials/releases/tag/v1.9.0)

## What is the first length?

Let $T=2^v$ be the exact power of two dividing the length $n$ of a polynomial of consecutive signs. The order of vanishing at one can be at most $T-1$. [Paper IX](https://github.com/alext512/littlewood-polynomials/tree/v1.8.1/papers/binary-range) decides the orders through $\lfloor\log_2 n\rfloor$ at sufficiently large $n$. Here we study three transitions at $\log_2 n\sim k/2$, for sufficiently large $v$.

At $k=T-3$ put $Q=765765$ and
$$
 M=\sum_{\substack{u\mid T/2\\u\ge2}}u\,2^{T/u-1}.
$$
The first attainable length with this exact power of two is **the first multiple of $Q$ at or above $M$ in the class $n\equiv T\bmod 2T$**. Its distance from $M$ is $2T$ times an integer of period 120 in $v$. Within the class every multiple of $Q$ at or above $M$ works.

This statement concerns all lengths in the specified class when taking the minimum. The further comparisons below require $15\mid n$.

* At order $T-3$ with $Q\nmid n$, use the first of $7,11,13,9,17$ missing from $n$. A minimum on one prime-power cycle gives a comparison with a polynomial allowance. Its cost is $2^{O(\log^2 k)}$ times a polynomial in the input size.
* At $T-2$ and $T-4$, several residue sums must be realized together. The comparison table and the list of lengths it leaves undecided take polynomial time in $k$. A quadratic approximation suffices within polynomial error when $77\mid n$. Adding the cubic term suffices when $7\mid n$.

The results cover exact order and order at least $k$. Allow arbitrary signs, prescribe reflection with sign $(-1)^k$ or forbid both reflections. Prescribed reflection can change the comparison. The starting exponent is ineffective, and an individual length inside an uncertainty interval may remain undecided.

## How to read the proofs

| Question | Pages in the PDF |
| --- | --- |
| What does each theorem assume? | [3–5](dyadic-thresholds.pdf#page=3) give the four statements, notation, prior work and dependencies. |
| How can a continuous test give signs? | [6–8](dyadic-thresholds.pdf#page=6) adapt the argument of IX-A to include first moments at roots of orders two, three and five. |
| Why does a single odd cost suffice? | [9–16](dyadic-thresholds.pdf#page=9) derive the binary obstruction and couple all the odd projections. |
| How is the endpoint attained? | [17–23](dyadic-thresholds.pdf#page=17) treat four progressions separately and match the derivative data. |
| How is the table computed? | [24–32](dyadic-thresholds.pdf#page=24) reduce the period, derive the list constraints and give the grid algorithm. |
| Why does the cubic correction matter? | [33–37](dyadic-thresholds.pdf#page=33) calculate its coefficient. The example at eleven excludes exponentially many lengths beyond the quadratic prediction. |

## Run the checks offline

From this directory use CPython 3.11 with assertions enabled. Only the standard library is needed.

~~~console
python -I -B verify.py
~~~

[The verifier](verify.py) compares 21 files with [SHA256SUMS](SHA256SUMS), regenerates the TeX in memory from the Markdown and checks the exact outputs below.

| Program | Scope |
| --- | --- |
| [first.py](checks/first.py) · [output](checks/first.txt) | Finite step in Part D (3), the period, minimum and index. Further tests of interpolation, transfers, derivative kernels and contrasts. |
| [cycle.py](checks/cycle.py) · [output](checks/cycle.txt) | Splitting on powers of two from 8 through 512. |
| [odd.py](checks/odd.py) · [output](checks/odd.txt) | Scale order, simultaneous realization and the minimum at nine. |
| [switches.py](checks/switches.py) · [output](checks/switches.txt) | Discrete slope, binary signs, paired lifts and adjustments of the masses. |
| [masses.py](checks/masses.py) · [output](checks/masses.txt) | Integral image and minima at nine and rational slope identities. |
| [cubic.py](checks/cubic.py) · [output](checks/cubic.txt) | Moment expansion, changes at the switches, polynomial witnesses and the example at eleven. |

Beyond the period calculation the tests are finite illustrations. The package contains written proofs without Lean verification and no general solver.

## Typesetting and reuse

[typeset.py](typeset.py) converts Markdown to TeX. Run `python -I -B typeset.py` to compare the TeX, or add `--write` to regenerate it after an edit. To typeset the matching TeX, run `python -I -B typeset.py --pdf` with Tectonic 0.17 and a populated TeX cache. This writes the PDF. Another toolchain can change its hash.

This is an AI-authored preprint. OpenAI Codex developed the mathematics, code and exposition. Separate AI sessions contributed internal review, editing and additional checks. No human peer review is claimed. [alext512](https://github.com/alext512), founder and research director of Alext512's Research Lab, set the research priorities and oversees publication. The original paper and code are dedicated to the public domain under [CC0 1.0](LICENSE). Third-party work retains its own terms.
