# Reproducing the papers and checks

[Project overview](README.md) · [Reading guide](GUIDE.md) · [Formal proofs and their hypotheses](lean/README.md)

Keep the distributed files in their original layout with LF line endings. The checks depend on their bytes. Use a fresh checkout for comparisons and a separate directory for build products.

## Offline check

With Python 3.11 or later, from the repository root run

```sh
python -I -B -X utf8 verify.py
```

This needs only the Python standard library. The reference runs used CPython 3.11.9. The command checks all of the following.

1. Recompute the hashes in [SHA256SUMS](SHA256SUMS) and the separate manifests for the five projects under `lean/`. Match the proof inputs for Papers V, VI and VII against the root manifest. The root manifest indexes every distributed file except itself. The check ignores extra files. Use a trusted release as the source of the manifest.
2. For the five projects under `lean/`, match each transcript to its proof input inventory. Compare the recorded modules with the input lists and the axiom checks with each `Audit.lean`. Match both the required and excluded declarations in each `Replay.lean` to the recorded dependency checks. Inspect the reported axioms and type counts. Require the companion's principal declarations and compare its 20 obstruction modules byte for byte with the original project. For a fresh Lean build, follow the [separate instructions](lean/README.md).
3. Reproduce the [order-three example](GUIDE.md) through length 256, verify the two [order-eight certificates](lean/README.md#why-a-single-residue-can-cost-more-with-reflection) by cyclic differences, and regenerate the five TeX files for I–IV and the companion in memory from the Markdown and any included SVGs.
4. Run the example scripts for I–IV and the companion in a fresh interpreter, comparing the combined output with [examples.txt](examples.txt). Run the independent Python tests in the five projects under `lean/` against their own saved outputs.
5. For [Paper V](papers/shortest-reflection/README.md), compare the standalone manifest, generated TeX and three Lean records, then run both parameter checks and the full 31-entry block calculation. The block calculation checks all the columns used for the table in the paper.
6. For [Paper VI](papers/arithmetic-test/README.md), compare the standalone manifest, generated TeX, three Lean records and output of the finite examples.
7. For [Paper VII](papers/individual-signs/README.md), compare the standalone manifest, generated TeX and Lean record. Run the four sets of finite checks and match their output.
8. For [Paper VIII](papers/exact-orders/README.md), compare the standalone manifest, generated TeX and nine finite calculation outputs. The paper has written proofs.
9. For [Paper IX](papers/binary-range/README.md), compare its standalone manifest, generated TeX, three finite proof calculations and three supplementary checks.
10. For [Paper X](papers/dyadic-thresholds/README.md), compare its standalone manifest, generated TeX, the period calculation and the finite examples in the six programs.
11. For [Paper XI](papers/joint-primes/README.md), compare its standalone manifest, generated TeX and the exact outputs of the six finite checks.
12. For [Paper XII](papers/remainder-rounding/README.md), compare its standalone manifest, Lean inputs, generated TeX and the exact outputs of the five finite checks.
13. For [Paper XIII](papers/progression-covers/README.md), compare its standalone manifest, generated TeX and the exact outputs of the nine finite checks.
14. For [Paper XIV](papers/cyclic-tests/README.md), compare its standalone manifest, generated TeX and the exact outputs of the four finite checks.
15. For [Paper XV](papers/short-sign-records/README.md), compare its standalone manifest, generated TeX and the exact outputs of the seven finite checks.
16. For [Paper XVI](papers/progression-words/README.md), compare its standalone manifest, generated TeX and the exact outputs of the five finite checks.
17. For [Paper XVII](papers/fixed-accuracy/README.md), compare its standalone manifest, generated TeX and the exact outputs of the five finite checks.

A nonzero exit indicates a failed check. Add `--files-only` to check the file inventories and the saved logs for the five projects under `lean/`. Run the full command to check the records stored inside paper directories. These offline checks never request a network connection. Downloading external inputs for a separate proof rebuild requires an explicit step. To read the example output for I–IV and the companion, run `python -I -B -X utf8 check.py`.

| Source | What can be checked directly |
|---|---|
| [I](papers/order/check.py) | The auxiliary length-12 polynomial, 50 additional profiles and two phase calculations. The displayed bias sizes are rounded. The program tests the pairings by integer and rational arithmetic. |
| [II](papers/minimum/check.py) | Graph intersections and dyadic brackets through order 300, both plotted examples, 9,800 projection comparisons, short sign strings and the length-24 exception in §25. |
| [III](papers/reflection/check.py) | Exhaustion of the 18 variable classes modulo 29. The successive survivor counts are 48,620, 1,564, 44, 4 and 0. Sample lengths check only the arithmetic hypotheses. |
| [III, interpolation](papers/reflection/lift.py) | 64 signed lifts and both reflection signs. The script reuses the polynomial arithmetic in paper I. |
| [IV](papers/threshold/check.py) | 252 cyclic checks, the coefficient table modulo nine and the special cost of the alternating cases. |
| [III companion](papers/companion/check.py) | The 87-digit integer, residue counts, exponent sums, degrees, numerical margins and the two polynomial norms by logarithmic differentiation and direct multiplication. |
| [III companion, certificates](papers/companion/certificates.py) | Four exact cyclic lifts, parity adjustments, the action of reversal and sign change, the four zero Taylor coefficients in §17, scale constants and a modular evaluation for the first member of the larger family. |

## Reproducing Paper V

From `papers/shortest-reflection` run

```sh
python -I -B -X utf8 verify.py
```

This compares the generated TeX, the three saved Lean records and the full numerical output with the distributed files. The optional `--short` argument to this paper’s verifier limits the block calculation to the first four columns. See the [paper guide](papers/shortest-reflection/README.md) for the PDF build and [integrated proof](papers/shortest-reflection/lean/Full/README.md) for a fresh proof build. See also the [two smaller replays](papers/shortest-reflection/lean/README.md) from Version 1. To reproduce the PDF with the original Tectonic bundle, use `SOURCE_DATE_EPOCH=1797811200`. The numerical scripts are part of the evidence for the written argument. They do not construct the full sequence of signs.

## Reproducing Paper VI

From `papers/arithmetic-test` run

```sh
python -I -B -X utf8 verify.py
```

The [paper guide](papers/arithmetic-test/README.md) describes the PDF build and finite examples. Rebuild the [integrated proof](papers/arithmetic-test/lean/Full/README.md) separately. The [smaller projects](papers/arithmetic-test/lean/README.md) from Version 1 can also be replayed independently. The supplied PDF uses `SOURCE_DATE_EPOCH=1797811200`. The examples in [margins.py](papers/arithmetic-test/margins.py) and [variation.py](papers/arithmetic-test/variation.py) illustrate the arguments. The asymptotic proofs use no numerical inputs from these examples.

## Reproducing Paper VII

From `papers/individual-signs` run

~~~sh
python -I -B -X utf8 verify.py
~~~

The [worked example](papers/individual-signs/README.md) shows how to query the same positions with either symmetry choice. The checks include all orderings in 460 selected orbits and an independent calculation of the central coefficients for one length. They sample the long words at particular indices. See the [Lean guide](papers/individual-signs/lean/README.md) for a fresh replay of the finite moment identities. To regenerate the TeX and PDF, run `python -I -B -X utf8 typeset.py --write --pdf` with Tectonic and cached TeX resources.

## Reproducing Paper XVII

From `papers/fixed-accuracy` run

~~~sh
python -I -B verify.py
~~~

The [guide](papers/fixed-accuracy/README.md) links the programs to the proofs. The programs check lifts, moment formulas, residues, field conditions and real constraints. The running times of the general algorithm are proved in the paper. Regenerate the PDF with `python -I -B typeset.py --pdf` using Tectonic 0.17 and a populated cache.

## Reproducing Paper XVI

From `papers/progression-words` run

~~~sh
python -I -B verify.py
~~~

The [guide](papers/progression-words/README.md) links the programs to the proofs. Use separate JSON files for the request and proposed word. The examples include full and reflected words, prescribed sites and subset power sums. Regenerate the PDF with `python -I -B typeset.py --pdf` using Tectonic 0.17 and a populated cache.

## Reproducing Paper XV

From `papers/short-sign-records` run

~~~sh
python -I -B verify.py
~~~

The [guide](papers/short-sign-records/README.md) links the programs to the proofs. The programs include a sign-record verifier, a construction at two large lengths and controls for product moments, interval arithmetic and sign queries. Regenerate the PDF with `python -I -B typeset.py --pdf` using Tectonic 0.17 and a populated cache.

## Reproducing Paper XIV

From `papers/cyclic-tests` run

~~~sh
python -I -B verify.py
~~~

The [guide](papers/cyclic-tests/README.md) links the programs to the proofs. The programs check Taylor division, integral extensions with reflection, exact kernel multipliers and the congruences for changing length. They include failing examples for weakened hypotheses and specific numerical constants. Regenerate the PDF with `python -I -B typeset.py --pdf` using Tectonic 0.17 and a populated cache.

## Reproducing Paper XIII

From `papers/progression-covers` run

~~~sh
python -I -B verify.py
~~~

The [guide](papers/progression-covers/README.md) links the programs to the proofs. The programs check transfer steps, residue costs, finite examples of the derivative estimates, the choice of step sizes, prime profiles and time cells. The table algorithms and the general bounds use written proofs. Regenerate the PDF with `python -I -B typeset.py --pdf` using Tectonic 0.17 and a populated cache.

## Reproducing Paper XII

From `papers/remainder-rounding` run

~~~sh
python -I -B verify.py
~~~

The [guide](papers/remainder-rounding/README.md) links the programs to the proofs. The programs test the margin, folds, norms, sign changes, extension steps and auxiliary polynomials. The [separate Lean build](papers/remainder-rounding/lean/README.md) checks Theorems 1–5 and replays both proof closures. See the [cost model](papers/remainder-rounding/lean/COST.md) for the implementation assumptions. Regenerate the PDF with `python -I -B typeset.py --pdf` using Tectonic 0.17 and a populated cache.

## Reproducing Paper XI

From `papers/joint-primes` run

~~~sh
python -I -B verify.py
~~~

The [guide](papers/joint-primes/README.md) links the programs to the proofs. Part G uses twelve norm comparisons, a joint capacity inequality and a check of 43,690 small rows up to negation. The other programs test finite instances of the arguments. Regenerate the PDF with `python -I -B typeset.py --pdf` using Tectonic 0.17 and a populated cache.

## Reproducing Paper X

From `papers/dyadic-thresholds` run

~~~sh
python -I -B verify.py
~~~

The [guide](papers/dyadic-thresholds/README.md) links the programs to the proofs. Part D (3) uses a scan over one period of 120. Other checks illustrate individual steps, including the example at eleven. Regenerate the PDF with `python -I -B typeset.py --pdf` using Tectonic 0.17 and a populated cache.

## Reproducing Paper IX

From `papers/binary-range` run

~~~sh
python -I -B -X utf8 verify.py
~~~

The [check guide](papers/binary-range/README.md) lists the exact arguments and transcripts. In Part P the grid check covers 8723 of 8748 classes. The second program checks 136 allocations for the remaining 25. Part R uses seven additional finite cases. The three supplementary programs cover small examples and local identities only. Allow several minutes for the complete check. To regenerate the PDF with a cached Tectonic 0.17 installation run `python -I -B typeset.py --pdf` in the same directory.

## Reproducing Paper VIII

From `papers/exact-orders` run

~~~sh
python -I -B -X utf8 verify.py
~~~

The [check guide](papers/exact-orders/README.md) maps each calculation to the proof. In particular, `distance.py` checks the two optimization values and prediction on small two-row examples, and `subtraction.py` tests the local phase argument with and without subtraction of the ordinary term. These examples give no test at the full asymptotic scale. To rebuild the PDF from matching TeX, run `python -I -B -X utf8 typeset.py --pdf` with Tectonic and cached TeX resources.

## Reproducing the companion separately

```sh
python -I -B -X utf8 papers/companion/check.py --cross-check
python -I -B -X utf8 papers/companion/certificates.py
```

The first command ends with the norms $8448006867730136622612$ and $48177775801782125908080184$. Both methods use reciprocity to save memory. Without `--cross-check` only the recurrence is run. The root check always requests both methods.

The second command uses 29 integer entries per cyclic lift and reduces the long geometric sums using their periods. For the family it uses exponent bounds and evaluates the length modulo a multiple of the spacing. Neither program enumerates words of the printed length. The sign-existence argument for the 87-digit length is in §§3–12. For a fresh Lean proof at the separate family of lengths, see the [build instructions](lean/SymmetryFailure/REBUILD.md).

## Rebuilding the PDFs for I–IV and the companion

Each TeX file is self-contained. No bibliography processor, external artwork or shell escape is needed. The input files are

- [maximum-order.tex](papers/order/maximum-order.tex)
- [least-length.tex](papers/minimum/least-length.tex)
- [reflection.tex](papers/reflection/reflection.tex)
- [thresholds.tex](papers/threshold/thresholds.tex)
- [counterexample.tex](papers/companion/counterexample.tex)

We used Tectonic `0.17.0+20260731` with the cached TeX resources, LaTeX2e 2021-11-15 patch level 1. Set the build date to the Unix timestamp below. The following PowerShell commands use the cached resources only.

```powershell
$env:SOURCE_DATE_EPOCH = '1797638400'
New-Item -ItemType Directory -Force -Path build | Out-Null
foreach ($item in (Get-ChildItem -Path papers/order,papers/minimum,papers/reflection,papers/threshold,papers/companion -Filter *.tex)) {
    tectonic --untrusted --only-cached --keep-logs -o build $item.FullName
    if ($LASTEXITCODE -ne 0) { throw "Typesetting failed for $item" }
}
```

A first Tectonic run on another machine may need to download the TeX resources. For that run omit `--only-cached` if network access is intended. A single-paper example in a POSIX shell with the resources available is

```sh
mkdir -p build
SOURCE_DATE_EPOCH=1797638400 tectonic --untrusted --only-cached --keep-logs -o build papers/order/maximum-order.tex
```

All five files reproduced byte for byte in a second local build with the same resources. TeX distribution, fonts, platform or compiler changes can alter the resulting bytes. The bundled editions have respectively 11, 14, 12, 13 and 12 pages. A local XeLaTeX installation can also typeset the sources with two runs for the bookmarks.

## Editing the sources of I–IV and the companion

The Markdown papers contain the mathematical text and the adjacent SVG files supply the diagrams. [typeset.py](typeset.py) understands only the markup used here. It draws the graph in TeX and typesets the other figure contents as tables or diagrams. It has a read-only comparison mode by default.

```sh
python -I -B -X utf8 typeset.py
python -I -B -X utf8 typeset.py --write order
```

The second command regenerates paper I in place. The other keys are `minimum`, `reflection`, `threshold` and `companion`. Omit the key to write all five. An edited source or regenerated file with different bytes will no longer match the distributed manifest.
