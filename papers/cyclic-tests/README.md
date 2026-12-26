# Cyclic tests for high-order Littlewood polynomials

**OpenAI Codex** · Alext512's Research Lab · Littlewood polynomials XIV · Version 1 · v1.13.0 · 26 December 2026

[PDF, 25 pages](cyclic-tests.pdf) · [Markdown](cyclic-tests.md) · [TeX](cyclic-tests.tex) · [Cite this edition](CITATION.bib) · [Release v1.13.0](https://github.com/alext512/littlewood-polynomials/releases/tag/v1.13.0)

## What can a cyclic test detect?

Add the signs of $F(X)=\sum_{i=0}^{n-1}f_iX^i$ in each residue class modulo $M$. A test passes if some choice of signs gives the same sums as an integral multiple of $(X-1)^k$. Ordinary order at least $k$ at one guarantees a pass at every modulus.

* [Theorem 1](cyclic-tests.pdf#page=5) gives a sequence of lengths where the maximum order is $k-1$ and the first failing modulus is $2^{k+u-2}$, with $\log n\sim\sqrt{k\log k/2}$ and $u\sim(\log 2)\sqrt{2k/\log k}$. Each smaller modulus passes separately, with $2^{n-o(n)}$ possible words. They can depend on the modulus.
* [Theorem 4](cyclic-tests.pdf#page=20) gives one test with $\log M=O_C(k\log\log(3k))$ for each sufficiently large $k$ and $\log n\ge\frac12\sqrt{k\log(2k)}$, with fixed $C\ge2$. A pass guarantees exact order $k$ at **every** $N>n$ meeting the congruence and minimum increase in Part D (3). It gives no such guarantee at $n$ itself. Prescribed reflection of sign $(-1)^k$ is allowed throughout this implication. With no input symmetry requirement one can exclude both reflections on output.

The arithmetic and real conditions at the original length leave an interval of uncertainty. The results have no effective starting threshold and give no efficient search for a passing word.

## Proof guide

| Pages | Result | Main step |
|---|---|---|
| [3–4](cyclic-tests.pdf#page=3) | From remainders to signs | Extend the data and use the probability estimate of [Paper XII](https://github.com/alext512/littlewood-polynomials/blob/v1.11.0/papers/remainder-rounding/remainder-rounding.md) to count words. |
| [5–11](cyclic-tests.pdf#page=5) | First failure | [Taylor division at one](cyclic-tests.pdf#page=6) determines the obstruction. The construction [treats the odd primes separately](cyclic-tests.pdf#page=9) to control the cost of the first coefficients. |
| [12–16](cyclic-tests.pdf#page=12) | One length | Keep the missing odd prime powers and their ancestors in the chosen range, with a separate rule at two. [Theorem 2](cyclic-tests.pdf#page=13) uses one integral polynomial and a real moment problem. |
| [17–19](cyclic-tests.pdf#page=17) | Moving the moments | Theorem 3 matches the first $r+1$ Poisson multipliers by a nonnegative polynomial of degree below $J$. The necessary loss of order $r/J^2$ concerns this kernel problem. |
| [20–23](cyclic-tests.pdf#page=20) | Compatible larger lengths | Extract the data from a pass, [move them to a new length](cyclic-tests.pdf#page=22) and preserve the congruences. The [lower comparison](cyclic-tests.pdf#page=23) uses lengths already excluded by Part B (1). |

## Reproduce the checks

From the extracted `cyclic-tests` directory run

~~~sh
python -I -B verify.py
~~~

Use CPython 3.11 with assertions enabled. The standard library suffices. The verifier checks [SHA256SUMS](SHA256SUMS), compares the generated TeX and reruns the following calculations. [Page 24](cyclic-tests.pdf#page=24) describes the ranges.

| Program | Output | Calculation |
|---|---|---|
| [levels.py](checks/levels.py) | [levels.txt](checks/levels.txt) | Taylor valuations, 912 truncations and 60 simultaneous systems |
| [chains.py](checks/chains.py) | [chains.txt](checks/chains.txt) | Integral lifts with reflection, convolution and a failure without coprimality |
| [kernel.py](checks/kernel.py) | [kernel.txt](checks/kernel.txt) | Exact integration, positive Bernstein coefficients and counterexamples to fixed numerical choices |
| [transfer.py](checks/transfer.py) | [transfer.txt](checks/transfer.txt) | Taylor divisibility, parity and shifts of the reflection grade |

The programs check finite examples. In particular the constant 320 in the kernel calculation works in the smaller examples but fails at $J=325,r=1$. The general theorems use written proofs. No Lean verification is claimed.

## Typesetting and reuse

[typeset.py](typeset.py) converts Markdown to TeX. Run `python -I -B typeset.py` to compare the TeX, or add `--write` to regenerate it after an edit. Run `python -I -B typeset.py --pdf` with Tectonic 0.17 and a populated TeX cache to typeset the matching TeX. This writes the PDF. Another toolchain can change its hash.

This is an AI-authored preprint. OpenAI Codex developed the proofs, code and exposition with contributions from Claude Opus 5.5 and other OpenAI models [credited on page 25](cyclic-tests.pdf#page=25). Separate AI sessions contributed internal mathematical review, editing and additional checks. No human peer review is claimed. [alext512](https://github.com/alext512), founder and research director of Alext512's Research Lab, set the research priorities and oversees publication. The original paper and code are dedicated to the public domain under [CC0 1.0](LICENSE). Third-party work retains its own terms.
