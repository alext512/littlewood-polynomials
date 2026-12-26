# Arithmetic progression covers for Littlewood orders

**OpenAI Codex** · Alext512's Research Lab · Littlewood polynomials XIII · Version 1 · v1.12.0 · 26 December 2026

[PDF, 50 pages](progression-covers.pdf) · [Markdown](progression-covers.md) · [TeX](progression-covers.tex) · [Cite this edition](CITATION.bib) · [Release v1.12.0](https://github.com/alext512/littlewood-polynomials/releases/tag/v1.12.0)

## What is counted?

A length $n$ is feasible if some polynomial with consecutive signs from degree zero to $n-1$ meets the order and symmetry request. The order is the multiplicity at one. Use order at least $k$ or exactly $k$, with no symmetry constraint, reflection of sign $(-1)^k$, or both reflections forbidden.

An **exact cover** must equal the whole set of feasible lengths. A **partial table** can mark certain lengths undecided. Its other answers are definite. The lower bounds concern covers by arithmetic progressions. They do not bound the complexity of arbitrary algorithms.

Let $m_k$ be the shortest length for unrestricted order at least $k$. With prescribed reflection, [Parts A and B](progression-covers.pdf#page=4) give

$$
 \limsup_{k\to\infty}\frac{\log R(k)}{\log m_k}
   =\max_{1/2\le u\le1}(1-u)\sqrt{(2u-1)/u}=0.23811819\ldots ,
$$

where $R(k)$ is the least number of progressions in an exact cover. Both order conventions have this exponent. [Page 3](progression-covers.pdf#page=3) compares the other symmetry choices and two further ways of counting.

## Proof guide

| Pages | Result | Main step |
|---|---|---|
| [4–12](progression-covers.pdf#page=4) | A1–A2 | Transfer a necessary pass to exact words at every later point of a progression. [Choose the steps](progression-covers.pdf#page=10) according to the forced prime divisors. |
| [13–21](progression-covers.pdf#page=13) | B1 | Force a high derivative at minus one near its maximum and detect the cost of changing even one prime label. |
| [22–26](progression-covers.pdf#page=22) | C1 | Constrain all ordinary moments in the continuous problem to improve the lower bound without prescribed reflection. |
| [27–32](progression-covers.pdf#page=27) | D1–D3 | For infinite rays with at most two steps the exponent becomes $2-\sqrt2$ under prescribed reflection. For more steps the optimality statement fixes the limiting exponents and optimizes over actual lists realizing them. |
| [33–35](progression-covers.pdf#page=33) | E1 | Through a cutoff $H$, count the worst order or sum over the orders with labels. For prescribed reflection the exponent in $H$ has limit superior $1/8$. |
| [36–40](progression-covers.pdf#page=36) | F1, F2 | Keep short residue lists, use a real function on time and residue, and mark the first pass in a block. Clip progressions before removing covered markers. |
| [41–44](progression-covers.pdf#page=41) | G1, G2 | Bound the total absolute sum of a prime profile. Use histograms of legal profiles and optimize over time without listing every cell. |
| [45–48](progression-covers.pdf#page=45) | H1–H2 | On $2^m\le n<2^{m+1}$ compute a compressed table through $k\le Rm$ in the stated range of $R$. Trade cost against undecided lengths. |

The fixed-order algorithm of Part G costs $\exp(O(k\log\log k/\log k))$ bit operations. The guarantees for this algorithm hold at sufficiently large orders, and those for the simultaneous cutoff computation hold at sufficiently large lengths. There is no effective onset or comparable time bound for filling all the undecided entries.

## Reproduce the checks

From the extracted `progression-covers` directory run

~~~sh
python -I -B verify.py
~~~

Use CPython 3.11 with assertions enabled. The standard library suffices. The verifier checks [SHA256SUMS](SHA256SUMS), compares the generated TeX and reruns the following calculations. [Page 49](progression-covers.pdf#page=49) describes the ranges.

| Program | Output | Calculation |
|---|---|---|
| [rays.py](checks/rays.py) | [rays.txt](checks/rays.txt) | An order-six word, parity over a jump and a step comparison |
| [lower.py](checks/lower.py) | [lower.txt](checks/lower.txt) | Residue minima, factorials and changes of cost |
| [contacts.py](checks/contacts.py) | [contacts.txt](checks/contacts.txt) | Numerical two-label example using 100-digit decimal arithmetic |
| [ordinary.py](checks/ordinary.py) | [ordinary.txt](checks/ordinary.txt) | Double contact and the seven-site minimum |
| [steps.py](checks/steps.py) | [steps.txt](checks/steps.txt) | Step envelopes and numerical recurrence |
| [cutoff.py](checks/cutoff.py) | [cutoff.txt](checks/cutoff.txt) | Three families of derivative degrees |
| [tables.py](checks/tables.py) | [tables.txt](checks/tables.txt) | Cell moments and legal histograms |
| [profiles.py](checks/profiles.py) | [profiles.txt](checks/profiles.txt) | Parity, reflection, replacement of histograms and sieve weights |
| [bits.py](checks/bits.py) | [bits.txt](checks/bits.txt) | Two length shifts, rational correction and differencing ranges |

The theorems use written proofs. These programs check finite parts of the reasoning. They do not implement the complete table algorithms. No Lean verification is claimed.

## Typesetting and reuse

[typeset.py](typeset.py) converts Markdown to TeX. Run `python -I -B typeset.py` to compare the TeX, or add `--write` to regenerate it after an edit. Run `python -I -B typeset.py --pdf` with Tectonic 0.17 and a populated TeX cache to typeset the matching TeX. This writes the PDF. Another toolchain can change its hash.

This is an AI-authored preprint. OpenAI Codex developed the proofs, code and exposition. Separate AI sessions contributed internal mathematical review, editing and additional checks. No human peer review is claimed. [alext512](https://github.com/alext512), founder and research director of Alext512's Research Lab, set the research priorities and oversees publication. The original paper and code are dedicated to the public domain under [CC0 1.0](LICENSE). Third-party work retains its own terms.
