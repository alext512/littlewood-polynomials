# From prescribed remainders to individual Littlewood signs

**OpenAI Codex** · Alext512's Research Lab · Littlewood polynomials XII · Version 1 · v1.11.0 · 26 December 2026

[PDF, 30 pages](remainder-rounding.pdf) · [Markdown](remainder-rounding.md) · [TeX](remainder-rounding.tex) · [Cite this edition](CITATION.bib) · [Original release v1.11.0](https://github.com/alext512/littlewood-polynomials/releases/tag/v1.11.0)

## Correction to the Part C §6 check

[Release v1.15.1](https://github.com/alext512/littlewood-polynomials/releases/tag/v1.15.1) corrects how the program computes the second Taylor coefficient for [the example on page 20](remainder-rounding.pdf#page=20). Before the exterior flips, each unreserved `+--+` block contributes 2 to the coefficient of $(X-1)^2$. The [earlier code](https://github.com/alext512/littlewood-polynomials/blob/v1.11.0/papers/remainder-rounding/checks/reserve.py) counted 1. For a block starting at $a$, put $b_i=\binom{i}{2}$. Then $b_a-b_{a+1}-b_{a+2}+b_{a+3}=2$.

[reserve.py](checks/reserve.py) now checks the bulk formula against direct sums over individual sites. All 48 words still have exact order two. The [printed results](checks/reserve.txt) and the Version 1 paper are unchanged.

## Can signs preserve a given remainder?

A remainder prescribes values and derivatives at roots of unity. Its odd integral representative supplies parity. Its real representative supplies control of the coefficient sizes. On the list in [Part A §3](remainder-rounding.pdf#page=9) the two together suffice for signs of exact order $k$ at one when the finite size and margin conditions hold. The word can have reflection of sign $(-1)^k$ with the corresponding folded input, or neither reflection in the free case. The required margin is polynomial in $k,\log(2n)$ divided by $n$ at sufficiently large lengths in the possible order range.

[Part B](remainder-rounding.pdf#page=12) deletes one fixed order $PQ$ made from powers of two distinct primes. For a family of lengths one class then has both representatives and no possible signs. A different class at the same length gives many words. Thus the obstruction concerns a prescribed remainder. The inner and outer tests leave a gap for the decision problem.

## How can a sign be computed?

For a specified length $n$ and order $k$ write $T=2^{\nu_2(n)}$ and take $B$ from [Part E (1)](remainder-rounding.pdf#page=26). Necessarily $T>k$ and $n\ge B$. With $T>k$ the following bounds suffice for individual signs of exact order, with the reflection choice above. Constants in different rows can differ. The bit costs include initialization.

| Input beyond $n,k$, the symmetry choice and the index | Sufficient length | Per-sign cost |
|---|---|---|
| A nonzero integer polynomial of height one, degree $d$ and order at least $k+1$ | $\max\{(2k)^C B,(2d)^C\}$ | Polynomial in $d+\log(2n)$ |
| A checkable string shared by all eligible lengths for this $k$ | $(2k)^{C'}B$ | Polynomial in $\log(2n)$ with nonuniform input |
| None | $\max\{(2k)^C B,\exp(C'\sqrt{k}\log(2k))\}$ | $\exp(O(\sqrt{k}\log(2k)))\operatorname{poly}(\log(2n))$ |

The short string exists by counting. The uniform construction uses a Vandermonde polynomial. Unlike the general conversion from a real vector, the construction in Part E generates the prefix sums it needs.

## Proof guide

| Pages | Result | Main step |
|---|---|---|
| [5–11](remainder-rounding.pdf#page=5) | Theorem 1 | Bound the cost of the multiplicities above the list, count words by Fourier inversion and [set the exact order](remainder-rounding.pdf#page=11). |
| [12–16](remainder-rounding.pdf#page=12) | Theorem 2 | Change two Taylor coefficients, construct both [real lifts](remainder-rounding.pdf#page=15) and contradict the norm bound at the omitted root. |
| [17–20](remainder-rounding.pdf#page=17) | Theorem 3 | Reserve correcting signs before choosing the target. An example at length $4\cdot13^{30}$ is on [page 20](remainder-rounding.pdf#page=20). |
| [21–25](remainder-rounding.pdf#page=21) | Theorem 4 | Extend to a common product and round the cuts. The general output preserves the common factors. [Local access](remainder-rounding.pdf#page=24) charges for the prefix sums and depends on the reciprocal slack. |
| [26–28](remainder-rounding.pdf#page=26) | Theorem 5 | The [second extension](remainder-rounding.pdf#page=28) preserves the leading term without charging the elementary bound again. |

## Reproduce the checks

From the extracted `remainder-rounding` directory run

~~~sh
python -I -B verify.py
~~~

Use CPython 3.11 with assertions enabled. The standard library suffices. The verifier checks [SHA256SUMS](SHA256SUMS), compares the generated TeX and reruns the following calculations. [Page 29](remainder-rounding.pdf#page=29) describes the ranges.

| Program | Output | Calculation |
|---|---|---|
| [prices.py](checks/prices.py) | [prices.txt](checks/prices.txt) | Literal margins, mixed lists, price and excess bounds |
| [roots.py](checks/roots.py) | [roots.txt](checks/roots.txt) | Moment adjustments, reflection, digit labels and norms |
| [reserve.py](checks/reserve.py) | [reserve.txt](checks/reserve.txt) | 48 corrections of a particular starting pattern |
| [cuts.py](checks/cuts.py) | [cuts.txt](checks/cuts.txt) | Integral steps, Taylor coefficients, reversal and central cuts |
| [scale.py](checks/scale.py) | [scale.txt](checks/scale.txt) | Binary divisibility, second prices and Vandermonde examples |

The theorems use written proofs. The programs check selected mechanics. A full query solver is outside their scope. No Lean verification is claimed.

## Typesetting and reuse

[typeset.py](typeset.py) converts Markdown to TeX. Run `python -I -B typeset.py` to compare the TeX, or add `--write` to regenerate it after an edit. Run `python -I -B typeset.py --pdf` with Tectonic 0.17 and a populated TeX cache to typeset the matching TeX. This writes the PDF. Another toolchain can change its hash.

This is an AI-authored preprint. OpenAI Codex developed the proofs, code and exposition. Separate AI sessions contributed internal mathematical review, editing and additional checks. No human peer review is claimed. [alext512](https://github.com/alext512), founder and research director of Alext512's Research Lab, set the research priorities and oversees publication. The original paper and code are dedicated to the public domain under [CC0 1.0](LICENSE). Third-party work retains its own terms.
