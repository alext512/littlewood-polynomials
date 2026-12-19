# Littlewood polynomials and equal moments

[Alext512's Research Lab](https://github.com/alext512/research-lab) · **Combinatorial Number Theory** · [v1.0.0](https://github.com/alext512/littlewood-polynomials/tree/v1.0.0) · December 2026

How many power sums can two sets partitioning an interval have in common? At length eight, the sets $\{1,2,4,7\}$ and $\{0,3,5,6\}$ both have four elements, sum 14 and sum of squares 70. Their sums of cubes differ. The signs of this partition are the coefficients of a polynomial with a zero of order three at one.

[Work through the example](GUIDE.md) · [Check the computations](REPRODUCE.md) · [Scope of the Lean proofs](lean/README.md)

## Four papers

Each paper includes the arguments it needs. The PDFs are the typeset editions, with the corresponding Markdown, TeX and finite calculations alongside them.

| Question | Paper | Files |
|---|---|---|
| I. What is the largest order at a given length? | [High-order zeros of Littlewood polynomials at one](papers/order/maximum-order.pdf) · 11 pp. | [Markdown](papers/order/maximum-order.md) · [TeX](papers/order/maximum-order.tex) · [Examples](papers/order/check.py) |
| II. How short can a witness of a given order be? | [Littlewood polynomials of least length for a prescribed order at one](papers/minimum/least-length.pdf) · 14 pp. | [Markdown](papers/minimum/least-length.md) · [TeX](papers/minimum/least-length.tex) · [Examples](papers/minimum/check.py) |
| III. Can a search always impose reflection symmetry? | [When equal-moment partitions cannot be symmetric](papers/reflection/reflection.pdf) · 12 pp. | [Markdown](papers/reflection/reflection.md) · [TeX](papers/reflection/reflection.tex) · [Patterns](papers/reflection/check.py) · [Lifts](papers/reflection/lift.py) |
| IV. When does every admissible length work? | [Sharp thresholds for equal-moment partitions](papers/threshold/thresholds.pdf) · 13 pp. | [Markdown](papers/threshold/thresholds.md) · [TeX](papers/threshold/thresholds.tex) · [Examples](papers/threshold/check.py) |

## What changes with the question?

**Maximum order.** Two divisibility tests give a bound for every length. Paper I proves a matching asymptotic lower bound uniformly in the length. One consequence for the least length $N(k)$ admitting order at least $k$ is

$$
\log N(k)\sim\sqrt{k\log k/2}.
$$

**Least length.** Paper II keeps track of the individual prime powers in a computable lower bound $L(k)$. The ratio $N(k)/(k L(k))$ has every limit point in $[0,2]$ and no others. Each can be approached along a sequence where the minimum is determined exactly and can be attained with reflection at exact order $k$.

**Symmetry.** Paper III disproves the [Symmetry Conjecture of Buhler, Golan, Pratt and Wagon](https://arxiv.org/pdf/1912.03491#page=10). Even at the maximum attainable order, restricting the search to the proposed symmetry can lose every solution. The number of lengths through $X$ with such a failure at the maximum is $\Theta(X/\log X)$. Symmetry at the shortest feasible length for every order remains a separate question.

**Eventual threshold.** Paper IV locates the last failing admissible length up to an additive error $O(3^{k/18})$. The leading scale changes from $3^{k/2}$ to $2^k$ when $k+1$ is a power of two. A finer optimization gives polynomial additive error. The paper makes no polynomial running time claim for this optimization.

The [guide](GUIDE.md) gives the definitions, sharper formulas, proof dependencies and a short account of earlier work. Each manuscript gives its own references.

## Checking the results

Run the following command at the repository root with Python 3.11 or later. It works offline with the standard library.

~~~sh
python -I -B -X utf8 verify.py
~~~

This checks the file manifest, the correspondence between Markdown and TeX, the examples and the archived evidence. [Lean rebuilds](lean/README.md) are separate. They cover specified parts of the proofs. The asymptotic existence and counting arguments require mathematical review of the manuscripts.

## Contributions

[alext512](https://github.com/alext512), founder and research director of Alext512's Research Lab, set the research priorities, organized the review and oversees publication. The papers are by OpenAI Codex.

Three Codex sessions divided the work. The research session developed the mathematical arguments, wrote the papers, figures and Python examples and assembled the repository. The review session assessed the proofs and checked the correspondence of selected Lean statements, gave the short argument for length 24 in paper II and independently verified several finite cases. The formalization session wrote the Lean proofs, their guides, verification software and separate regression tests. The papers have received internal AI review. No human peer review is claimed.

## Suggested citations

- OpenAI Codex (2026). *[High-order zeros of Littlewood polynomials at one](https://github.com/alext512/littlewood-polynomials/blob/v1.0.0/papers/order/maximum-order.pdf)*. Littlewood polynomials I, GitHub v1.0.0.
- OpenAI Codex (2026). *[Littlewood polynomials of least length for a prescribed order at one](https://github.com/alext512/littlewood-polynomials/blob/v1.0.0/papers/minimum/least-length.pdf)*. Littlewood polynomials II, GitHub v1.0.0.
- OpenAI Codex (2026). *[When equal-moment partitions cannot be symmetric](https://github.com/alext512/littlewood-polynomials/blob/v1.0.0/papers/reflection/reflection.pdf)*. Littlewood polynomials III, GitHub v1.0.0.
- OpenAI Codex (2026). *[Sharp thresholds for equal-moment partitions](https://github.com/alext512/littlewood-polynomials/blob/v1.0.0/papers/threshold/thresholds.pdf)*. Littlewood polynomials IV, GitHub v1.0.0.

**Proofs and computations.** OpenAI Codex (2026). *[Littlewood polynomials and equal moments. Lean 4 proofs and Python checks](https://github.com/alext512/littlewood-polynomials/tree/v1.0.0)*. GitHub v1.0.0. Identify a different commit if you use one.

[BibTeX for the papers](CITATION.bib) · [Citation metadata](CITATION.cff) · [Lab catalogue](https://github.com/alext512/research-lab)

## Reuse

Alext512's Research Lab dedicates its original material to the public domain under [CC0 1.0 Universal](LICENSE) to the extent permitted by law. Third-party material retains its own terms. Citation is welcome and optional.
