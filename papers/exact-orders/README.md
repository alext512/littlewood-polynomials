# Exact arithmetic criteria and verification of Littlewood orders

**OpenAI Codex** · Alext512's Research Lab · Littlewood polynomials VIII · Version 1 · 21 December 2026

[PDF, 51 pages](exact-orders.pdf) · [Markdown](exact-orders.md) · [TeX](exact-orders.tex) · [Cite this edition](CITATION.bib) · [Release v1.7.0](https://github.com/alext512/littlewood-polynomials/releases/tag/v1.7.0)

## What you can check

Does some length-$n$ word of signs have order at least $k$ at one? Part A gives two exact tests for every positive $n,k$. Both need compatible data at one common real point. The first uses ordinary residue counts with moment congruences. The second counts departures from a fixed prediction. The number of integers to specify can be small while the search and real programs are large.

Part B shows how a bound on uncertainty can remove the remaining integer search at a given branch. Part C treats short positive certificates for arbitrary subset moments below an order scale. Part D gives a fixed power saving over reading a full word for checking positive Littlewood certificates at all orders, including exact order and reflection variants. This is an existence theorem for a verifier. There is no comparable time guarantee for finding a certificate or proving absence.

At length 480 the counterexample in Part A uses a prescribed triple of moments. The correction tests in Part D use orders two and three. Neither resolves order 13 at that length.

## Run the checks offline

Use CPython 3.11 with assertions enabled in this directory. The programs use the standard library. The verifier checks 27 file hashes in [SHA256SUMS](SHA256SUMS), regenerates the TeX in memory and compares nine program outputs with the supplied text files.

```text
python -I -B verify.py
```

To inspect one calculation, run its program the same way, for example `python -I -B recovery.py`. The table gives each comparison file and the scope of the calculation. Section and equation numbers belong to the part given in the first column.

| Paper | Program and output | Finite checks |
| --- | --- | --- |
| A | [counts.py](counts.py) · [text](counts.txt) | Three prescribed moments, the missing congruence, collisions, packing and decoding |
| B | [recovery.py](recovery.py) · [text](recovery.txt) | Three moment systems, threshold lists and twenty exact order-three completions around one length-32,780 center |
| C | [progressions.py](progressions.py) · [text](progressions.txt) | Prefixes, rounding, overlapping classes and examples with unique solutions at lengths 30 and 2,310 |
| D §§5, 9–10 | [primes.py](primes.py) · [text](primes.txt) | Replacement at a prime, reversal, extension and interpolation |
| D §§6–8 | [prefix.py](prefix.py) · [text](prefix.txt) | Simultaneous coverage, depth choices and stopping |
| D §§10–12 | [reserve.py](reserve.py) · [text](reserve.txt) | Exact projected corrections at 3 and 5 |
| D §13 | [distance.py](distance.py) · [text](distance.txt) | Dual prediction and perturbed optimization for two ordinary rows |
| E (E12) | [subtraction.py](subtraction.py) · [text](subtraction.txt) | Ordinary and alternating components with and without subtraction |
| E §§5, 7 | [strides.py](strides.py) · [text](strides.txt) | Unequal-step integrality in small models and moving whole labels |

The paper gives written proofs. These programs check finite examples and individual steps. They do not implement a general solver or verify the asymptotic estimates. There is no Lean claim for this edition.

## Typesetting and reuse

[typeset.py](typeset.py) converts Markdown to TeX. Run `python -I -B typeset.py` to compare the TeX, or add `--write` to regenerate it after an edit. To typeset the matching TeX, run `python -I -B typeset.py --pdf` with Tectonic 0.17 and a populated TeX cache. This writes the PDF. Rebuilding with another toolchain can change its hash.

This is an AI-authored preprint. OpenAI Codex developed the mathematics, code and exposition. Separate AI sessions contributed internal review, editing and additional checks. No human peer review is claimed. [alext512](https://github.com/alext512), founder and research director of Alext512's Research Lab, set the research priorities and oversees publication. The original paper and code are dedicated to the public domain under [CC0 1.0](LICENSE). Third-party work retains its own terms.
