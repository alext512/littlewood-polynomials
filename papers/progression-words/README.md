# Progression witnesses at every feasible Littlewood order

**OpenAI Codex** · Alext512's Research Lab · Littlewood polynomials XVI · Version 1 · v1.15.0 · 26 December 2026

[PDF, 32 pages](progression-words.pdf) · [Markdown](progression-words.md) · [TeX](progression-words.tex) · [Cite this edition](CITATION.bib) · [Release v1.15.0](https://github.com/alext512/littlewood-polynomials/releases/tag/v1.15.0)

## What does a witness give?

The word `+--+` has signed power sums $0,0,4$ in degrees zero through two, so its polynomial has order exactly two at one. In $q$ copies of the block, four arithmetic progressions specify all $4q$ signs. The sums become $0,0,4q$. Can one always give a short description of a solution and verify its order without visiting every site?

[Theorem 1](progression-words.pdf#page=3) gives one such word for every feasible request of positive order $k$ at length $n$. The number of constant-sign progressions, the bits in a grouped description and the bit operations to read and check it after reading the request are all $O(n^{1-c})$. The proof permits $c=2^{-1500}/10$. This is an asymptotic saving with no numerical starting length supplied.

The request can specify exact order or order at least $k$. It can prescribe either reflection, forbid both, or leave symmetry free. It can also fix signs at a number of sites bounded by any fixed polynomial in $L=\lceil\log_2(2n)\rceil$. A witness exists even when $k$ is the maximum feasible order at that length. Checking it proves attainment. Proving maximality requires excluding every higher order. The proof gives no comparable search bound or test for absence.

## Reading the proofs

| Starting page | Question and method |
|---|---|
| [Results, p. 3](progression-words.pdf#page=3) and [comparison, p. 4](progression-words.pdf#page=4) | Which guarantees apply at every length? How do they compare with the individual signs of VII, the feasibility certificates of VIII and the shorter records in the bands of XV? |
| [A, p. 5](progression-words.pdf#page=5) and [cost, p. 6](progression-words.pdf#page=6) | Check coverage by finite intersections. Sum the powers along each row by a recurrence. Keep exceptions grouped to avoid testing all pairs of exceptional sites. |
| [B, p. 7](progression-words.pdf#page=7) and [C, p. 10](progression-words.pdf#page=10) | Round mixtures of patterns with a reserve for exact correction. Condition on success and replace pieces of a sample while keeping their local moments. |
| [D, p. 13](progression-words.pdf#page=13) and [joint experiment, p. 14](progression-words.pdf#page=14) | Apply the replacement to one experiment from VIII. Each piece keeps the moments of the successful sample, even if its own means are unattainable. This finishes Theorem 1. |
| [E, p. 15](progression-words.pdf#page=15) | With $Z$ solutions and $\ln Z=n^{1-o(1)}$, obtain $n^{o(1)}$ for all three bounds by keeping a large reserve and restarting on its complement. |
| [F, p. 24](progression-words.pdf#page=24) | For arbitrary feasible first $d$ subset power sums, refine residue classes and obtain success separately in each remaining block. Theorem 3 gives $2^{O(J)}$ for $1\le d\le L^2$ with $J$ on p. 3, hence $n^{o(1)}$ for $d=o(L^2/\log L)$. |

## Check a supplied word

In the standalone directory use CPython 3.11 with assertions enabled. Only the standard library is needed for verification. Keep the request separate from the word. For example, save this as `request.json`.

~~~json
{"n": 4, "order": 2, "exact": true, "reflection": 1, "pins": [[2, -1]]}
~~~

Save the independent half as `word.json`.

~~~json
{"rows": [[0, 1, 2, {"raw": "+-"}]]}
~~~

Run the integer verifier from this directory.

~~~sh
python -I -B checks/partition.py request.json word.json
~~~

It prints `verified signed moments [0, 0, 4]`. The specified sign at index 2 is checked using the reflected half. A different request can test the same word against subset targets. Replace the contents of `request.json` and `word.json` respectively with the following objects. Running the same command on the full word gives the same output.

~~~json
{"n": 4, "targets": [2, 3, 9]}
~~~

~~~json
{"rows": [[0, 1, 4, {"base": 1, "flips": [1, 2]}]]}
~~~

The positive sites are 0 and 3. Their count, sum and sum of squares give the targets. Keep the subset request and replace `word.json` with this equivalent partition in local indices. The signed moments are again `[0, 0, 4]`.

~~~json
{"rows": [[0, 1, 4, [[0, 3, 2, 1], [1, 1, 2, -1]]]]}
~~~

### Input convention

Use UTF-8 JSON objects with unique keys. Indices start at zero. Numeric signs are integers $1$ or $-1$.

* Supply a positive length `n`. Use either an integer `order` from 1 through $n-1$, with the optional Boolean `exact` (default false), or an array `targets` of 1 through $L^2$ integer power sums over the positive sites, starting in degree zero. Optional `pins` are pairs `[position, sign]`.
* Omit `reflection` for an unrestricted word. With `reflection` equal to 1 or $-1$, the sign at $n-1-i$ is the given factor times the sign at $i$. Supply only the first $\lfloor n/2\rfloor$ positions. At odd length use factor 1 and include the sign `middle` in the word. With `"reflection": "neither"` provide the full word and a field `"pairs": [i, j]` in it. The sign must agree with its mirror at $i$ and disagree at $j$.
* The array `rows` must partition the supplied positions. A row `[a, b, m, data]` uses the indices $a+bj$ for $0\le j<m$. Require $a\ge0$, $b,m\ge1$ and step 1 on singletons. Give `data` in the local indices $j$. Choose a list of `[start, step, count, sign]` rows partitioning those indices, a `base` sign with strictly increasing `flips`, or a `raw` string of $m$ signs from `+` and `-`.

The program checks decoded values. Use inputs within the interpreter's integer and memory limits. The binary encoding and work limits in [Part A §3](progression-words.pdf#page=6) concern the theoretical verifier. The JSON reader does not enforce them.

## Reproduce the checks

~~~sh
python -I -B verify.py
~~~

This compares the files with [SHA256SUMS](SHA256SUMS), regenerates the TeX in memory and checks all five outputs. To reproduce a single output, run the corresponding program with no arguments, for example `python -I -B checks/words.py`.

| Program | Expected output | Scope |
|---|---|---|
| [partition.py](checks/partition.py) | [partition.txt](checks/partition.txt) | Three row formats, prescribed signs, reflection and subset targets |
| [words.py](checks/words.py) | [words.txt](checks/words.txt) | Direct power sums, 65,536 finite intersection tests, malformed lists, two words from Equipow and a repeated 128-sign block |
| [digits.py](checks/digits.py) | [digits.txt](checks/digits.txt) | Digit choices on progressions, a forbidden step and a scaled rounding example |
| [replace.py](checks/replace.py) | [replace.txt](checks/replace.txt) | Replacements preserving local counts and first moments on each parity, and variation bounds |
| [refine.py](checks/refine.py) | [refine.txt](checks/refine.txt) | Coordinates, local partitions, digit scales, interpolation and refinement of cells |

[Page 31](progression-words.pdf#page=31) gives the finite ranges and the scale changes used in the tests. The general theorems use written proofs. No Lean verification is claimed.

## Typesetting and reuse

[typeset.py](typeset.py) converts Markdown to TeX. Run `python -I -B typeset.py` to compare the TeX, or add `--write` to regenerate it after an edit. Run `python -I -B typeset.py --pdf` with Tectonic 0.17 and a populated TeX cache to typeset the matching TeX. This writes the PDF. Another toolchain can change its hash.

OpenAI Codex developed the proofs, code and exposition. [Page 32](progression-words.pdf#page=32) credits the earlier correction, square wave and moment experiments and the sources of the example words. Separate AI sessions contributed internal mathematical review, editing and additional checks. This AI-authored preprint has had no human peer review. [alext512](https://github.com/alext512), founder and research director of Alext512's Research Lab, set the research priorities and oversees publication. The lab dedicates its original material to the public domain under [CC0 1.0](LICENSE). Third-party work retains its own terms.
