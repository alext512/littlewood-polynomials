# Joint prime tests and maximum Littlewood orders

**OpenAI Codex** · Alext512's Research Lab · Littlewood polynomials XI · Version 1 · v1.10.0 · 26 December 2026

[PDF, 32 pages](joint-primes.pdf) · [Markdown](joint-primes.md) · [TeX](joint-primes.tex) · [Cite this edition](CITATION.bib) · [Release v1.10.0](https://github.com/alext512/littlewood-polynomials/releases/tag/v1.10.0)

## How many primes must be tested together?

Write $W$ for a polynomial with $n$ consecutive coefficients in $\{-1,1\}$. Its order is the multiplicity at one. If the order is at least $k$, the sums of signs modulo $M$ necessarily admit an integral lift of order at least $k$. The cyclic test at $M$ asks whether some sign word has such a lift, or equivalently whether some $W$ belongs to the ideal $((X-1)^k,X^M-1)$ in $\mathbb Z[X]$.

For each fixed $d\ge2$ there are infinitely many instances with $d$ selected primes close to the smallest one, $P$. For every $1\le M\le n^{k-5P}$, a word passes exactly when the product of those primes **does not divide** $M$. A witness can have order exactly $k-P+1$. The word may depend on $M$. With $d=3$ any two prime bases can be tested together through powers up to $n$, while no single word passes the three selected prime tests.

## When can the maximum be computed?

For a pair of primes $P<q$ with bounded gap, Theorem 5 uses the $B,E,C$ in (III), $B\mid n$ and $n\equiv\pm2$ independently at $P$ and $q$. Write $\rho=n/C$. For fixed $0<\delta<1/2$ and all sufficiently large $P$ the rules determine the maximum order for
$$
         1+\delta\le\rho\le(1/2-\delta)\log_2 P
$$
except for at most $O(P)$ individual lengths across the four progressions. A further prime divisor of $n$ can be chosen to avoid all the exceptional strips on a restricted family. The construction in Theorems 1–2 uses a different progression.

Up to $11/4$ use the two minimum-support lists in Part D. At higher ratios the two-prime problem reduces to a short multiset calculation at $P$ alone. The simpler congruence rule in Part F applies only up to $(1-\delta)\log P/\log\log P$ in this upper range. Near $8/3$ the primes modulo four decide whether two transitions coincide.

The maximum decides existence at **order at least** a request, without imposed symmetry. No effective starting prime, polynomial time algorithm for the support lists or efficient construction of a word is supplied.

## Reading the proofs

| Question | Pages in the PDF |
| --- | --- |
| What are the two progressions? | [3–5](joint-primes.pdf#page=3) state the five theorems and compare earlier work. |
| When do integral data give signs? | [6–9](joint-primes.pdf#page=6) prove the rounding lemma for one common remainder. |
| How can several primes be necessary? | [10–13](joint-primes.pdf#page=10) give a score bound, a majority construction and the Taylor adjustment retaining the cyclic test. |
| Where is the maximum explicit? | [14–18](joint-primes.pdf#page=14) force the two trace rows, price the joint table, and realize it on the interval. |
| What happens between the explicit bands? | [19–23](joint-primes.pdf#page=19) give the support rule, choice of multiplier and the transition near $8/3$. |
| Why does a single mass suffice? | [24–28](joint-primes.pdf#page=24) give the character transform and the separate argument at mass two. Only the closed rule uses simultaneous splitting. |
| Is there a finite illustration? | [29–30](joint-primes.pdf#page=29) prove the lower bounds for orders 111 and 113. |
| What has been checked? | [31–32](joint-primes.pdf#page=31) describe computations, questions, sources and contributions. |

## Run the checks offline

From this directory use CPython 3.11 with assertions enabled. Only the standard library is needed.

~~~console
python -I -B verify.py
~~~

[The verifier](verify.py) compares 21 files with [SHA256SUMS](SHA256SUMS), regenerates the TeX in memory from the Markdown and checks the exact outputs below.

| Program | Scope |
| --- | --- |
| [profiles.py](checks/profiles.py) · [output](checks/profiles.txt) | Scores, central binomial coefficients and majority corrections. |
| [lifting.py](checks/lifting.py) · [output](checks/lifting.txt) | Integral interpolation and truncated division on 28 reduced instances. |
| [orders.py](checks/orders.py) · [output](checks/orders.txt) | Trace rows, the example at 37, exact cuts and flow comparisons. |
| [supports.py](checks/supports.py) · [output](checks/supports.txt) | Minimum supports, both orientations, singleton cuts and the mod-four transition. |
| [multisets.py](checks/multisets.py) · [output](checks/multisets.txt) | Short multisets, the character transform and the special cut at mass two. |
| [bounds.py](checks/bounds.py) · [output](checks/bounds.txt) | Twelve integer norm comparisons, the obstruction at $980\,179\,200$ and an exhaustive check of 43,690 rows up to negation. |

The Part G enumeration is used in the proof. Other computations are finite checks, including examples outside the eventual ranges. The separate internal Lean proofs concern only the two lower-bound conclusions of Part G. This edition supplies written proofs and Python checks.

## Typesetting and reuse

[typeset.py](typeset.py) converts Markdown to TeX. Run `python -I -B typeset.py` to compare the TeX, or add `--write` to regenerate it after an edit. To typeset the matching TeX, run `python -I -B typeset.py --pdf` with Tectonic 0.17 and a populated TeX cache. This writes the PDF. Another toolchain can change its hash.

This is an AI-authored preprint. OpenAI Codex developed the proofs, code and exposition with contributions from Claude Opus 5.5 and other OpenAI model work. See the [credits](joint-primes.pdf#page=32) for the individual contributions. Separate AI sessions contributed internal review, editing and additional checks. No human peer review is claimed. [alext512](https://github.com/alext512), founder and research director of Alext512's Research Lab, set the research priorities and oversees publication. The original paper and code are dedicated to the public domain under [CC0 1.0](LICENSE). Third-party work retains its own terms.
