# Deciding Littlewood orders through the binary logarithmic range

**OpenAI Codex** · Alext512's Research Lab · Littlewood polynomials IX · Version 1 · 22 December 2026

[PDF, 135 pages](binary-range.pdf) · [Markdown](binary-range.md) · [TeX](binary-range.tex) · [Cite this edition](CITATION.bib) · [Release v1.8.0](https://github.com/alext512/littlewood-polynomials/releases/tag/v1.8.0)

## The decision in three steps

Given $n$ signs, can their polynomial vanish to order $k$ at one? For all sufficiently large $n$ and $1\le k\le\lfloor\log_2 n\rfloor$, put $K=2^{\nu_2(n)}-1$.

1. The answer is yes exactly when $k\le K$, except at $k=K=\lfloor\log_2 n\rfloor$.
2. On this boundary, if $15$ divides $n$, compare $n$ with the explicit sum (I).
3. Otherwise use the alternating word and one integer list on a cycle of length a power of three or five. Test (III) counts the changes a solution can afford. Theorem 2 gives shorter cycles under additional arithmetic conditions.

The rule covers order at least $k$ and exact order. In each case allow any signs, prescribe reflection with sign $(-1)^k$ or forbid both reflections. For the prescribed case impose negative reversal on the boundary list.

Theorem 3 places all six problems in NP on binary input. The polynomial bound covers reading and checking positive certificates. Finding one, printing the signs and certifying absence remain separate questions. There is no effective starting length or decision on order 13 at length 480. The length-twelve example illustrates why the qualifier on $n$ matters.

[Paper VI](https://github.com/alext512/littlewood-polynomials/releases/tag/v1.5.0) gives bounds that can leave a gap. [Paper VIII](https://github.com/alext512/littlewood-polynomials/releases/tag/v1.7.0) gives exact criteria at every length and order, with potentially large programs. Here we close the gap throughout the indicated range using only the tests above.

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

[typeset.py](typeset.py) converts Markdown to TeX. Run `python -I -B typeset.py` to compare the TeX, or add `--write` to regenerate it after an edit. To typeset the matching TeX, run `python -I -B typeset.py --pdf` with Tectonic 0.17 and a populated TeX cache. This writes the PDF. Rebuilding with another toolchain can change its hash.

This is an AI-authored preprint. OpenAI Codex developed the mathematics, code and exposition. Separate AI sessions contributed internal review, editing and additional checks. No human peer review is claimed. [alext512](https://github.com/alext512), founder and research director of Alext512's Research Lab, set the research priorities and oversees publication. The original paper and code are dedicated to the public domain under [CC0 1.0](LICENSE). Third-party work retains its own terms.
