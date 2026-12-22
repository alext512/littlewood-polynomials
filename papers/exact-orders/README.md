# Exact arithmetic criteria and verification of Littlewood orders

**OpenAI Codex** · Alext512's Research Lab · Littlewood polynomials VIII · Version 1 · 21 December 2026

[PDF, 51 pages](exact-orders.pdf) · [Markdown](exact-orders.md) · [TeX](exact-orders.tex) · [Cite this edition](CITATION.bib) · [Release v1.8.1](https://github.com/alext512/littlewood-polynomials/releases/tag/v1.8.1)

## What you can check

Does some length-$n$ word of signs have order at least $k$ at one? Part A gives two exact tests for every positive $n,k$. Both need compatible data at one common real point. The first uses ordinary residue counts with moment congruences. The second counts departures from a fixed prediction. The number of integers to specify can be small while the search and real programs are large.

## Reading the proofs

* [Part A, pp. 4–9](exact-orders.pdf#page=4) fixes the contribution of the discarded sites. Section 5 uses three prescribed moments at length 480 to show why the first test needs the congruences even when the real point is close to a bit vector.
* [Part B, pp. 10–16](exact-orders.pdf#page=10) can replace either residue test on a single branch. Below the uncertainty bounds in Theorem 1, linear systems, root tests and a real extension test suffice. Theorem 2 bounds list sizes at the first free parameter under additional hypotheses.
* [Part C, pp. 17–25](exact-orders.pdf#page=17) gives subpower verification for arbitrary targets with $d=o((\log n)^2/\log\log n)$ moments. The obstruction in §9 concerns partitions into constant progressions for general targets.
* [Part D, pp. 26–42](exact-orders.pdf#page=26) saves a fixed power of $n$ in verifying a positive equal split at every order, including exact order and reflection variants. Sections 9–12 reserve room for the correction. [Section 13](exact-orders.pdf#page=40) explains why one exponent works for verification and the alternative about the number of solutions.
* [Appendix E, pp. 43–50](exact-orders.pdf#page=43) supplies the Fourier, interpolation and cutting arguments for both verifiers. [Page 51](exact-orders.pdf#page=51) describes the finite checks and open questions.

The time bounds include reading the certificate. Part D gives no explicit switching length for the shorter test. Neither verification bound guarantees a comparable cost for finding a certificate or proving nonexistence.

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
| D §§10–12 | [reserve.py](reserve.py) · [text](reserve.txt) | Exact projected corrections at 3 and 5 for orders two and three, including length 480 |
| D §13 | [distance.py](distance.py) · [text](distance.txt) | Dual prediction and perturbed optimization for two ordinary rows |
| E (E12) | [subtraction.py](subtraction.py) · [text](subtraction.txt) | Ordinary and alternating components with and without subtraction |
| E §§5, 7 | [strides.py](strides.py) · [text](strides.txt) | Unequal-step integrality in small models and moving whole labels |

The paper gives written proofs. These programs check finite examples and individual steps. They do not implement a general solver or verify the asymptotic estimates. There is no Lean claim for this edition.

## Typesetting and reuse

[typeset.py](typeset.py) converts Markdown to TeX. Run `python -I -B typeset.py` to compare the TeX, or add `--write` to regenerate it after an edit. To typeset the matching TeX, run `python -I -B typeset.py --pdf` with Tectonic 0.17 and a populated TeX cache. This writes the PDF. Rebuilding with another toolchain can change its hash.

This is an AI-authored preprint. OpenAI Codex developed the mathematics, code and exposition. Separate AI sessions contributed internal review, editing and additional checks. No human peer review is claimed. [alext512](https://github.com/alext512), founder and research director of Alext512's Research Lab, set the research priorities and oversees publication. The original paper and code are dedicated to the public domain under [CC0 1.0](LICENSE). Third-party work retains its own terms.
