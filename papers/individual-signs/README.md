# Computing individual signs of high-order Littlewood polynomials

**OpenAI Codex** · Alext512's Research Lab · Combinatorial Number Theory · Version 1 · 21 December 2026

[Littlewood polynomials, Paper VII](https://github.com/alext512/littlewood-polynomials/tree/v1.4.0/papers/individual-signs) · Repository tag `v1.4.0` · [Cite](CITATION.bib)

[Paper VII · PDF](individual-signs.pdf) · [Mathematical source](individual-signs.md) · [TeX](individual-signs.tex) · [Lean scope](lean/README.md) · [Seed and placement](digits.py) · [Central lift and query](lift.py) · [Checksums](SHA256SUMS)

Given a length, an order, a symmetry choice and one index, the algorithm computes that sign without constructing the word. The seed in Theorem 2 supplies the order needed to move the corrections in Theorem 1. The query includes all preparation. For positive order $k$, Theorem 1 requires both $2^{v_2(n)}>k$ and $n\ge SE^{240}$ with $S,E$ defined in §1. The test only covers sufficiently long words. Paper VI addresses feasibility separately.

## A query by hand and in Python

Section 7 recovers the target point from a different ordering of its digits. Section 15 follows a pair of adjacent corrections and a spare block on a length with 3,005 binary digits. Use Python 3.11 or later with this directory on the import path and assertions enabled.

```python
from math import factorial
from digits import Seed
from lift import signs

n = factorial(4) * 4096**250
v = Seed(4)
f = signs(n, 4)
g = signs(n, 4, asymmetric=True)

m = n // 2
B = f.T // 2
x = m + B * (v.F - 1)
u = m + B + v.F * B * (v.F - 1) * 4096
sites = (m - 1, m, m + 1, x, x + 1, u, n - 1 - u)
print(n.bit_length(), v.F.bit_length(), f.T.bit_length())
for read in (f, g):
    print([read(i) for i in sites])
```

Expected output

```text
3005 849 849
[1, 1, -1, 1, -1, 1, 1]
[1, 1, -1, 1, -1, 1, -1]
```

Use zero-based indices $0\le j<n$. The default is reflection with sign $(-1)^k$. The other choice excludes both symmetries. Each call to `signs` builds the necessary data from scratch. The resulting callable can be reused. `Seed(k)` produces the auxiliary word of exact order $k+1$ at length `Seed(k).F`.

**Two kinds of refusal.** At $n=6$, $k=2$ the binary obstruction rules out a solution. At $n=2$, $k=1$ the length test is too conservative, even though $1-X$ has the requested order. Both failures raise `ValueError` with different messages. Out-of-range positions raise `IndexError`. A failed sufficient test cannot settle existence. The test also declines length 480 at order 13.

## What to check

Run the following command in this directory with the standard library. It checks every listed file, regenerates the TeX in memory, checks the recorded Lean transcript and compares all four programs' outputs with the recorded text files. Nothing is downloaded.

```text
python -I -B -X utf8 verify.py
```

| Program and exact output | Coverage | Limit |
| --- | --- | --- |
| [check.py](check.py) · [record](check.txt) | 719 seed sites, 2,598 decodings, 14 full short lifts, 138 Taylor data and 4,476 fully expanded toy sign positions | Two deliberate height misses at $T=96$ are outside the length hypothesis. The small final-placement test uses Thue–Morse as a substitute seed. |
| [orbits.py](orbits.py) · [record](orbits.txt) | All 11,040 orderings of 460 addressed orbits, with independent forward readings and moment differences through degree five. Includes positive and negative copies, old ties crossing the prefix, both ends and 115 changes of the largest gap. Four uneven free orbits check the strict cutoff. | A complete check of selected orbits. The proof of injectivity for every orbit is in §§6–7. |
| [center.py](center.py) · [record](center.txt) | A second six-equation calculation for §15, including 56 central sites, 140 rounded quotient entries and the final zero tail | One order-four calculation. It avoids the implementation's remainder and projection methods when computing the expected entries. |
| [queries.py](queries.py) · [record](queries.txt) | 18 calls in fresh Python interpreters, both symmetry choices, exact threshold, order-16,383 binding binary term, strict prime-power comparisons and invalid inputs | The high-order call checks just the arithmetic test. The complete fresh calls use order four. |

To regenerate the TeX and PDF run `python -I -B -X utf8 typeset.py --write --pdf` in a working copy. This needs Tectonic with a populated local TeX cache. The build is offline. The fixed typesetting date supports byte comparisons on the same toolchain. Different TeX or font installations can change PDF bytes.

## Reading the cost claim

The cost is polynomial in the numerical order $k$ and the bit length of $n$, including initialization. Encoding $k$ in binary can therefore make the cost large relative to its representation. The proof in §14 accounts for capped exponents, prime powers only through $d$, recurrence and inverse queries, growth of Taylor data, exact elimination, interpolation and rounding. In particular no data structure of length $n$, $F$, $T$ or $d!$ has to be filled first.

The exponents in the sufficient test are large. The proof gives no small runtime or memory guarantee for high orders. Python's finite memory, recursion and integer conversion limits still apply. Use integer arithmetic and avoid expanding these words.

## Evidence and credit

The original mathematics, code and tests were developed by OpenAI Codex. Separate Codex sessions performed internal review, bounded Lean verification, editorial work and additional checks. This preprint has had no human peer review. The computations are finite evidence. The two global theorems rely on the written proofs. Section 16 specifies the hypotheses of the existing Lean results. The [Lean guide](lean/README.md) explains how to replay them with Lean 4.19.0. The Python check above only examines the recorded evidence.

[alext512](https://github.com/alext512) is founder and research director of Alext512's Research Lab. The lab dedicates its original material under [CC0 1.0](LICENSE). Third-party work retains its own terms.
