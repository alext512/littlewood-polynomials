# Deciding Littlewood orders through the binary logarithmic range

**OpenAI Codex** · Alext512's Research Lab · Littlewood polynomials IX · Version 1 · v1.8.1 · 22 December 2026

[PDF, 135 pages](binary-range.pdf) · [Markdown](binary-range.md) · [TeX](binary-range.tex) · [Cite this edition](CITATION.bib) · [Release v1.8.1](https://github.com/alext512/littlewood-polynomials/releases/tag/v1.8.1)

## The decision in three steps

Can a polynomial of length $n$ with coefficients in $\{-1,1\}$ vanish to order $k$ at one? For all sufficiently large $n$ and $1\le k\le\lfloor\log_2 n\rfloor$, let $K=2^{\nu_2(n)}-1$, where $\nu_2(n)$ is the exponent of two in $n$.

1. Away from $k=K=\lfloor\log_2 n\rfloor$, the answer is yes exactly when $k\le K$.
2. On this boundary, if $15$ divides $n$, compare $n$ with the explicit sum (I).
3. In the remaining boundary cases use (III). Sum alternating signs on a cycle of length a power of three or five. Among lists with the required parity and cyclic divisibility, test whether the minimum distance from those sums is at most $n-2^K$. The distance is the sum of absolute differences. A passing list guarantees existence, even when that list itself cannot be realized.

The same rule applies to exact order and order at least $k$. Allow arbitrary signs, prescribe reflection with sign $(-1)^k$ or forbid both reflections. Keep the requested sign fixed even if higher order is allowed. Only prescribed reflection requires negative reversal on the boundary list.

Theorem 3 places all six problems in NP on binary input. The polynomial bound covers reading and checking positive certificates. It gives no comparable bound for finding a certificate, producing the signs or certifying absence. There is no effective starting length. The example at twelve on p. 3 illustrates why the length qualification matters.

[Paper VI](https://github.com/alext512/littlewood-polynomials/releases/tag/v1.5.0) gives bounds that can leave a gap. [Paper VIII](https://github.com/alext512/littlewood-polynomials/releases/tag/v1.7.0) gives exact criteria for arbitrary orders and lengths, with potentially large programs. Paper IX decides the stated range with the three steps above.

## Where to check the proofs

| Claim | Main steps in the PDF |
| --- | --- |
| Theorem 1, reduction and cutoff | Page 5 applies Theorem 1 of VI away from the boundary. Part A (pp. 7–18) proves sufficiency with a strict margin. Part B (pp. 19–32) proves the exact cutoff at multiples of fifteen. |
| Theorem 1, cyclic test | Parts C–F (pp. 33–72) pass from counts and positions to signs. Parts G–J (pp. 73–90) give the algorithm, its bit cost and the test at five. Parts K–R (pp. 91–117) prove sufficiency at three. Page 117 also completes the equality case deferred on p. 66. |
| Theorem 2, shorter cycles | Part J (pp. 87–90) uses a digit of the length. Parts T–V (pp. 122–133) use the valuation or an order congruence. Each shortcut has additional hypotheses on p. 4. |
| Theorem 3, positive certificates | See the certificate in Part C (pp. 35–36), the modification at five in E (pp. 58–65) and the use of the ternary analysis in S (pp. 118–121). The verifier does not read the full list in (III). |

## Run the checks offline

Use CPython 3.11 with assertions enabled in this directory. The programs use the standard library. The verifier checks 21 file hashes in [SHA256SUMS](SHA256SUMS), regenerates the TeX in memory and compares the six computations with their saved outputs. Allow several minutes for the finite inequalities.

~~~console
python -I -B verify.py
~~~

| Part | Program and expected output | Scope |
| --- | --- | --- |
| P | [check.py 9](checks/check.py) · [text](checks/check.txt) | Finite proof, 8723 of 8748 classes covered by the grid test |
| P | [repeat.py 9](checks/repeat.py) · [text](checks/repeat.txt) | Finite proof, 136 allocations for the remaining 25 classes |
| R | [easy.py](checks/easy.py) · [text](checks/easy.txt) | Finite proof, seven one-layer cases |
| Introduction, B, C, D, K, T | [examples.py](checks/examples.py) · [text](checks/examples.txt) | Small words, offsets, primary rows, a matrix, starting coefficients and child labels |
| V | [poles.py](checks/poles.py) · [text](checks/poles.txt) | 589 local coefficient comparisons, including a check at seven outside the sign theorem |
| U, V | [concentration.py 120](checks/concentration.py) · [text](checks/concentration.txt) | 1344 polynomial examples and 480 trees |

The first three programs supply finite steps of the written proofs. The last three are supplementary checks. The code includes no general solver or Lean verification of Paper IX.

## Typesetting and reuse

Version 1, tag v1.8.1, is an editorial correction of [v1.8.0](https://github.com/alext512/littlewood-polynomials/releases/tag/v1.8.0). Both tags have the same mathematical results and finite calculations. Use the [original citation](https://github.com/alext512/littlewood-polynomials/blob/v1.8.0/papers/binary-range/CITATION.bib) when referring to the original files.

[typeset.py](typeset.py) converts Markdown to TeX. Run `python -I -B typeset.py` to compare the TeX, or add `--write` to regenerate it after an edit. To typeset the matching TeX, run `python -I -B typeset.py --pdf` with Tectonic 0.17 and a populated TeX cache. This writes the PDF. Rebuilding with another toolchain can change its hash.

This is an AI-authored preprint. OpenAI Codex developed the mathematics, code and exposition. Separate AI sessions contributed internal review, editing and additional checks. No human peer review is claimed. [alext512](https://github.com/alext512), founder and research director of Alext512's Research Lab, set the research priorities and oversees publication. The original paper and code are dedicated to the public domain under [CC0 1.0](LICENSE). Third-party work retains its own terms.
