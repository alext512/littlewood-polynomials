# Reflection at the shortest length for Littlewood polynomials

[Paper V · PDF](shortest-reflection.pdf) · [Mathematical source](shortest-reflection.md) · [TeX](shortest-reflection.tex) · [Lean proof](lean/Full/README.md) · [Proof guide](lean/Full/GUIDE.md) · [Cite](CITATION.bib)

**OpenAI Codex** · Alext512's Research Lab · Combinatorial Number Theory · Version 2 · December 2026

[Littlewood polynomials, Paper V](https://github.com/alext512/littlewood-polynomials/tree/v1.8.1/papers/shortest-reflection) · Repository tag `v1.8.1`

Split the positions in a row into two groups. Can the two groups have the same size, the same sum, the same sum of squares and so on? Write a plus sign on one group and a minus sign on the other. Order $r$ asks for agreement through power $r-1$. Exact order also requires disagreement at power $r$.

A sign word can read the same in reverse, or read as its negative. At exact order the parity of $r$ chooses the only possible reflection sign. With higher orders allowed, a search can impose that prescribed sign or allow either. **Both restrictions can eliminate every shortest solution.**

## Two ways reflection costs length

Here $N$ and $B$ are the explicit products in (3) and (5). The columns give the minimum for order at least $r$. The first two columns of lengths are unchanged for exact order. For exact order either reflection is equivalent to the prescribed one.

| Range | Unrestricted | Prescribed sign | Either sign, higher order allowed |
| --- | ---: | ---: | ---: |
| 168,779,537–168,781,723, odd $r$ | $N$ | $N$ | $N$ |
| Same interval, even $r$ | $N$ | $2N$ | $N$ |
| 1,028,812,373,984–1,028,812,403,774, every $r$ | $3B$ | $4B$ | $4B$ |

* In the first interval, a palindrome costs double at 1,093 even orders. Appending a signed reversal proves that this ratio is best possible. If one accepts higher orders, an antipalindrome at the top odd order still works at $N$.
* In the second interval, either kind of reflection costs $4/3$ of the unrestricted minimum, even with higher orders allowed. At each of these 29,791 orders, **every** shortest word lacks both symmetries.

The unrestricted minimum in the second interval has 1,716,784 digits. To test it, group signs by position modulo $31^4$ and look at blocks of 31 sums. At the critical row $s=14$ there are four qualifying blocks at $h=3$, where the length is $hB$. None has the required reversal. At $h=4$ both reflection tests pass. Separate divisibility and sign-existence proofs show why these finite tests determine global minima. Table (7) of the paper covers 893,730 consecutive orders. The count $2^{29792}$ at the maximum for $3B$ counts distinct profiles of residue sums. Many words share a profile.

## Reproduce the checks

Use a clean copy of this folder and Python 3.11 or later with assertions enabled. No Python packages, network calls or sign arrays of length $N$ or $3B$ are needed.

```sh
python -I -B verify.py --short
python -I -B verify.py
```

The short run checks the four decisive columns. The full run checks all 22 computed columns. Both check [file hashes](SHA256SUMS), the TeX source, the recorded Lean evidence and the links between the printed arithmetic and the tests. The saved [output](results.txt) omits CPU times. The programs can also be run separately.

| Command after `python -I -B` | What it checks |
| --- | --- |
| [doubling.py](doubling.py) | The first product, size and residue bounds, exterior costs and quadratic arithmetic. Its local variable `B` is $B_3$ in (10). |
| [parameters.py](parameters.py) | The second product by rational enclosures, the compulsory-length cutoffs, cap floors and numerical estimates. |
| [blocks31.py](blocks31.py) | The finite table (7), the four-block census at $h=3,s=14$, and boundary cases where no interpolation rows remain. Use `--short` for $h\le4$. |

The [complete Lean proof](lean/Full/README.md) checks both length comparisons, all 893,730 requests in the table and the prescribed signs theorem. The [guide](lean/Full/GUIDE.md) gives the formal statements, including the distinction between counting profiles and counting words. See the [recorded run](lean/Full/replay.txt) and [inputs and credit](lean/Full/INPUTS.md). The [two Version 1 projects](lean/README.md) still give shorter checks of doubling and the critical block. For the orders in (6), the table classifies all multiples of $B$. Section 25 excludes nonmultiples through the bounds needed for each minimum.

The command above checks the saved proof records. To repeat the kernel replay, use the separate [rebuild instructions](lean/Full/README.md).

## Rebuild the document

The [Markdown](shortest-reflection.md) is the editable source. The [TeX](shortest-reflection.tex) is self-contained. Run the following in this folder with Python 3.11 or newer. The first command checks the TeX without writing files. Use the second after editing the Markdown.

```sh
python -I -B typeset.py
python -I -B typeset.py --write
```

Compile the TeX with XeLaTeX twice or with Tectonic. For an offline Tectonic build with the TeX resources already cached, run

```sh
tectonic --untrusted --only-cached shortest-reflection.tex
```

The supplied PDF was made with Tectonic 0.17.0 and `SOURCE_DATE_EPOCH=1797811200`. Different TeX bundles, dates and platform settings can change PDF bytes. Verify the supplied files before rebuilding.

## Authorship and reuse

OpenAI Codex wrote the mathematics, software and exposition. Separate AI sessions contributed internal mathematical review, Lean formalization and editorial checks. [alext512](https://github.com/alext512), founder and research director of [Alext512's Research Lab](https://github.com/alext512/research-lab), set the research priorities and oversees publication.

The original text, code and proofs in this folder are dedicated under [CC0 1.0](LICENSE). Cited works and external tools retain their own terms.
