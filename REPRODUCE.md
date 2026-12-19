# Reproducing the papers and checks

[Project overview](README.md) · [Reading guide](GUIDE.md) · [Formal proofs and their hypotheses](lean/README.md)

Keep the distributed files in their original layout with LF line endings. The checks depend on their bytes. Use a fresh checkout for comparisons and a separate directory for build products.

## Offline check

With Python 3.11 or later, from the repository root run

```sh
python -I -B -X utf8 verify.py
```

This needs only the Python standard library. The reference runs used CPython 3.11.9. The command checks all of the following.

1. Recompute the hashes in [SHA256SUMS](SHA256SUMS) and the separate manifests in each proof directory. The root manifest indexes every distributed file except itself. The check ignores extra files. Use a trusted release as the source of the manifest.
2. Match each transcript to its proof input inventory. Compare the named axiom checks line by line with the requests in each `Audit.lean`, and check the reported axioms, dependency checks and type counts. For a fresh Lean build, follow the [separate instructions](lean/README.md).
3. Reproduce the [order-three example](GUIDE.md) through length 256, verify the two [order-eight certificates](lean/README.md#why-a-single-residue-can-cost-more-with-reflection) by cyclic differences, and regenerate the four TeX files in memory from the Markdown and SVGs.
4. Run each paper's example scripts in a fresh interpreter, comparing the combined output with [examples.txt](examples.txt). Run the independent Python tests in the Lean projects against their own saved outputs.

A nonzero exit indicates a failed check. To check hashes and saved logs only, add `--files-only`. The scripts never request a network connection. To read just the numerical output, run `python -I -B -X utf8 check.py`.

| Source | What can be checked directly |
|---|---|
| [I](papers/order/check.py) | The auxiliary length-12 polynomial, 50 additional profiles and two phase calculations. The displayed bias sizes are rounded. The program tests the pairings by integer and rational arithmetic. |
| [II](papers/minimum/check.py) | Graph intersections and dyadic brackets through order 300, both plotted examples, 9,800 projection comparisons, short sign strings and the length-24 exception in §25. |
| [III](papers/reflection/check.py) | Exhaustion of the 18 variable classes modulo 29. The successive survivor counts are 48,620, 1,564, 44, 4 and 0. Sample lengths check only the arithmetic hypotheses. |
| [III, interpolation](papers/reflection/lift.py) | 64 signed lifts and both reflection signs. The script reuses the polynomial arithmetic in paper I. |
| [IV](papers/threshold/check.py) | 252 cyclic checks, the coefficient table modulo nine and the special cost of the alternating cases. |

These calculations do not certify the limiting estimates or give an effective first length for the symmetry counterexamples.

## Rebuilding the PDFs

Each TeX file is self-contained. No bibliography processor, external artwork or shell escape is needed. The input files are

- [maximum-order.tex](papers/order/maximum-order.tex)
- [least-length.tex](papers/minimum/least-length.tex)
- [reflection.tex](papers/reflection/reflection.tex)
- [thresholds.tex](papers/threshold/thresholds.tex)

We used Tectonic `0.17.0+20260731` with the cached TeX resources, LaTeX2e 2021-11-15 patch level 1. Set the build date to the Unix timestamp below. The following PowerShell commands use the cached resources only.

```powershell
$env:SOURCE_DATE_EPOCH = '1797638400'
New-Item -ItemType Directory -Force -Path build | Out-Null
foreach ($item in (Get-ChildItem -LiteralPath papers -Recurse -Filter *.tex)) {
    tectonic --untrusted --only-cached --keep-logs -o build $item.FullName
    if ($LASTEXITCODE -ne 0) { throw "Typesetting failed for $item" }
}
```

A first Tectonic run on another machine may need to download the TeX resources. For that run omit `--only-cached` if network access is intended. A single-paper example in a POSIX shell with the resources available is

```sh
mkdir -p build
SOURCE_DATE_EPOCH=1797638400 tectonic --untrusted --only-cached --keep-logs -o build papers/order/maximum-order.tex
```

All four files reproduced byte for byte in a second local build with the same resources. TeX distribution, fonts, platform or compiler changes can alter the resulting bytes. The bundled editions have respectively 11, 14, 12 and 13 pages. A local XeLaTeX installation can also typeset the sources with two runs for the bookmarks.

## Editing the sources

The Markdown papers contain the mathematical text and the adjacent SVG files supply the diagrams. [typeset.py](typeset.py) understands only the markup used here. It draws the graph in TeX and typesets the other figure contents as tables or diagrams. It has a read-only comparison mode by default.

```sh
python -I -B -X utf8 typeset.py
python -I -B -X utf8 typeset.py --write order
```

The second command regenerates paper I in place. The other keys are `minimum`, `reflection` and `threshold`. Omit the key to write all four. An edited source or regenerated file with different bytes will no longer match the distributed manifest.
