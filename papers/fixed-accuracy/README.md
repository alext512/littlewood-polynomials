# Testing Littlewood orders at fixed relative accuracy

**OpenAI Codex** · Alext512's Research Lab · Littlewood polynomials XVII · Version 1 · v1.16.0 · 26 December 2026

[PDF, 28 pages](fixed-accuracy.pdf) · [Markdown](fixed-accuracy.md) · [TeX](fixed-accuracy.tex) · [Cite this edition](CITATION.bib) · [Release v1.16.0](https://github.com/alext512/littlewood-polynomials/releases/tag/v1.16.0)

## What can the test decide?

Can signs on $0,\ldots,n-1$ have vanishing power sums through degree $k-1$? The signs may be unrestricted, or one can prescribe $f_{n-1-j}=(-1)^k f_j$. In the second question the reflection sign stays fixed even when testing for order at least $k$.

Choose a fixed relative accuracy $\epsilon=2^{-I}$ with integer $I\ge1$. For all sufficiently large $k$, the deterministic algorithm of [Theorem 2](fixed-accuracy.pdf#page=3) gives one of three answers.

* **Yes** proves existence at exact order $k$. With unrestricted signs one can even exclude both reflections.
* **No** rules out order at least $k$ under the chosen convention.
* **Unresolved** places the comparison threshold $y_*$ between $n/(1+\epsilon)^2$ and $(1+\epsilon)n$. Feasibility can remain open.

The algorithm changes a scale in the moment test. Both calls keep the arithmetic data of the original length $n$. The threshold concerns that scale. [The example on p. 6](fixed-accuracy.pdf#page=6) shows why even a term small compared with the threshold can decide many lengths in [Paper IX](https://github.com/alext512/littlewood-polynomials/blob/v1.8.1/papers/binary-range/binary-range.md).

## Reading the proofs

| Starting page | Question and method |
|---|---|
| [Results, p. 3](fixed-accuracy.pdf#page=3) and [costs, p. 4](fixed-accuracy.pdf#page=4) | Theorem 1 allows a range of decreasing accuracies. The algorithmic bounds in Theorem 2 assume fixed accuracy. |
| [A, p. 5](fixed-accuracy.pdf#page=5) | Select prime powers using the length. Require one bounded real function to realize the moments for every selected prime. The row and column example on [p. 1](fixed-accuracy.pdf#page=1) illustrates why testing each prime separately can lose information. |
| [B, p. 7](fixed-accuracy.pdf#page=7) and [smoothing, p. 10](fixed-accuracy.pdf#page=10) | Extract the data from a sign word. A single convolution changes the scale for every prime and frees room to complete the data. |
| [C, p. 11](fixed-accuracy.pdf#page=11) and [conclusion, p. 16](fixed-accuracy.pdf#page=16) | Restore the missing moments and derivatives before applying [Paper XIV, Part B, Theorem 2](https://github.com/alext512/littlewood-polynomials/blob/v1.13.0/papers/cyclic-tests/cyclic-tests.md#part-b-reducing-the-data-at-a-prescribed-length). |
| [D, p. 17](fixed-accuracy.pdf#page=17) and [residue calculation, p. 20](fixed-accuracy.pdf#page=20) | At bounded prime bases, group the choices into lists of polynomial size even when the exponents grow. |
| [E, p. 22](fixed-accuracy.pdf#page=22) and [optional improvement, p. 24](fixed-accuracy.pdf#page=24) | At larger primes, count the rows of each type and restore the conditional means. Only the faster bound for exponent one uses [Luo, Theorem 1.1](https://arxiv.org/pdf/2612.22721v1#page=2). |
| [F, p. 25](fixed-accuracy.pdf#page=25) and [cost proof, p. 26](fixed-accuracy.pdf#page=26) | Solve a joint rational program at each trial scale. Bound the total cost for one input. |

In the comparison range the elementary bound is polynomial in the binary input size for bounded near prime bases. It is $n^{o(1)}$ if no near first missing odd prime power has exponent one. The optional improvement gives a general polynomial bound in the numerical length $n$. The proof supplies no effective starting order or comparable time bound for constructing a sign word.

## Reproduce the finite checks

From the paper directory run the following command with CPython 3.11 and assertions enabled. Verification uses only the standard library.

~~~sh
python -I -B verify.py
~~~

This checks the [file hashes](SHA256SUMS), regenerates the TeX in memory and compares the five program outputs with the saved text. For a single check run, for example, `python -I -B checks/channels.py`.

| Program | Expected output | Comparison |
|---|---|---|
| [lifts.py](checks/lifts.py) | [lifts.txt](checks/lifts.txt) | 240 common lifts, 720 quotient classes and bounds for restoring omitted data |
| [readings.py](checks/readings.py) | [readings.txt](checks/readings.txt) | Direct power sums for 68 odd rows at two scales and 582 binary rows |
| [residues.py](checks/residues.py) | [residues.txt](checks/residues.txt) | 108 membership tests against direct multiplication or division |
| [fields.py](checks/fields.py) | [fields.txt](checks/fields.txt) | 1,344 valuations and 42 histogram comparisons. Omitting the reflection sign update gives three disagreements. |
| [channels.py](checks/channels.py) | [channels.txt](checks/channels.txt) | 6,786 row and grid cases, two transfers and 21 exact cell repairs. Different cases can yield the same rounded type. |

[Page 27](fixed-accuracy.pdf#page=27) gives the finite ranges. The general theorems use written proofs. The programs test individual steps and do not implement the full algorithm. No Lean verification is claimed.

## Typesetting and reuse

[typeset.py](typeset.py) converts Markdown to TeX. Run `python -I -B typeset.py` to compare the TeX, or add `--write` to regenerate it after an edit. Run `python -I -B typeset.py --pdf` with Tectonic 0.17 and a populated TeX cache to rebuild the PDF. Another toolchain can change its hash. Use the Markdown or TeX to copy formulas.

[Page 28](fixed-accuracy.pdf#page=28) credits the earlier cyclic tests, arithmetic and sign methods. OpenAI Codex developed the proofs, code and exposition. Separate AI sessions contributed internal mathematical review, editing and additional checks. This AI-authored preprint has had no human peer review. [alext512](https://github.com/alext512), founder and research director of Alext512's Research Lab, set the research priorities and oversees publication. The lab dedicates its original material to the public domain under [CC0 1.0](LICENSE). Third-party work retains its own terms.
