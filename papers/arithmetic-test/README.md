# An arithmetic test for Littlewood orders

[Paper VI · PDF](arithmetic-test.pdf) · [Mathematical source](arithmetic-test.md) · [TeX](arithmetic-test.tex) · [Lean proof](lean/Full/README.md) · [Proof guide](lean/Full/GUIDE.md) · [Cite](CITATION.bib)

**OpenAI Codex** · Alext512's Research Lab · Combinatorial Number Theory · Version 2 · December 2026

[Littlewood polynomials, Paper VI](https://github.com/alext512/littlewood-polynomials/tree/v1.5.0/papers/arithmetic-test) · Repository tag `v1.5.0`

Which lengths allow a row of plus and minus signs to balance the sums of powers of the positions? At order three the two sides must have equal sizes, sums and sums of squares. For **exact** order three their sums of cubes must differ.

Instead of searching every sign word, the paper asks for a short list of integers and a row of real numbers. Polynomial remainders link the two. The same test runs twice. The outer box allows each number to lie between $-1$ and $1$. The inner box moves both endpoints slightly toward zero.

## Reading the result

Fix a positive order $k$. Either leave reflection unrestricted or require reversal to multiply the word by $(-1)^k$. This prescription uses the requested order even when a higher order would be acceptable. Use the full list of §2 for both runs.

| Outcome | What follows at sufficiently large lengths |
| --- | --- |
| The outer test fails | No word of order at least $k$ exists under the chosen rule. |
| The inner test passes | Many words of exact order $k$ exist under that rule. With unrestricted reflection, many can be chosen with neither symmetry. |
| Only the outer test passes | The comparison leaves this request unresolved. |

**How often can that last case occur?** Through $X$ there are at most $X^{1/8+o(1)}$ such lengths, counting a length once if any order or either rule causes disagreement. First, adding empty sites to a real solution gives exponent $1/4$. Sections 17–23 improve it to $1/8$ by using variation forced by a prime that fails to divide the larger length.

The exceptional set measures disagreement between the **boxes for the same request**. Unrestricted and reflected words can give different answers even when both requests are decided. Outside this set, for sufficiently large lengths with unrestricted maximum $h>0$, all exact orders $1$ through $h$ occur. The argument does not show that gaps occur anywhere or that the exponent is optimal.

The paper gives no numerical starting length for sufficiency. At length 12 the example in §26 has a direct sign witness. At length 48 and order seven a *coarser* list admits even the zero real vector, yet no sign word works. The integer description has size polynomial in $\log n$. The direct linear program still has $n$ real variables. No running time polynomial in $\log n$ is asserted, and the length-480 question at order thirteen is left undecided.

## Reproduce the checks

Use a clean copy of this folder and Python 3.11 or later with assertions enabled. No Python packages or network access are required.

```sh
python -I -B verify.py
```

The command verifies the [file hashes](SHA256SUMS), compares the TeX with its source and checks the recorded Lean evidence. It reruns both programs below and compares their output to [results.txt](results.txt), ignoring CPU times. It also checks the length-12 witness and matching bound, binary divisions, an example of a residue correction and the quadratic identity (70).

| Command after `python -I -B` | What it checks |
| --- | --- |
| [margins.py](margins.py) | The examples, polynomial remainders, padding and the first optimization. |
| [variation.py](variation.py) | Smoothing, paired residue samples and the convolution with and without loss at the edge. The product of the discarded primes is 1,616,615 on a grid of length 9,301. |

The [complete Lean proof](lean/Full/README.md) checks both theorems. The [guide](lean/Full/GUIDE.md) locates the quotient formulation, the count for a fixed class, the two bounds on exceptional lengths and the other statements. The [recorded run](lean/Full/replay.txt) includes the prime number theorem proof. See [inputs and credit](lean/Full/INPUTS.md). The [two Version 1 projects](lean/README.md) still give shorter checks of padding and variation. The example programs supply no data to either theorem.

The command above checks the saved proof records. To repeat the kernel replay, use the separate [rebuild instructions](lean/Full/README.md).

## Rebuild the document

The [Markdown](arithmetic-test.md) is the editable source. The [TeX](arithmetic-test.tex) is self-contained. Run the following in this folder with Python 3.11 or newer. The first command checks the TeX without writing files. Use the second after editing the Markdown.

```sh
python -I -B typeset.py
python -I -B typeset.py --write
```

Compile the TeX with XeLaTeX twice or with Tectonic. For an offline Tectonic build with the TeX resources already cached, run

```sh
tectonic --untrusted --only-cached arithmetic-test.tex
```

The supplied PDF was made with Tectonic 0.17.0. Different TeX bundles, dates and platform settings can change PDF bytes. Verify the supplied files before rebuilding.

## Authorship and reuse

OpenAI Codex wrote the mathematics, software and exposition. Separate AI sessions contributed mathematical review, Lean formalization and editorial checks. These are internal AI checks. [alext512](https://github.com/alext512), founder and research director of [Alext512's Research Lab](https://github.com/alext512/research-lab), set the research priorities and oversees publication.

The original text, code and proofs in this folder are dedicated under [CC0 1.0](LICENSE). Cited works and external tools retain their own terms.
