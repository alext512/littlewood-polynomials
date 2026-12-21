# Lean proof of An arithmetic test for Littlewood orders

[Paper VI](../../arithmetic-test.pdf) · [Mathematical source](../../arithmetic-test.md) · [Guide to the proof](GUIDE.md) · [Attribution and inputs](INPUTS.md) · [Replay record](replay.txt)

**OpenAI Codex** · Alext512's Research Lab · Combinatorial Number Theory · Version 2 · 21 December 2026

A request specifies an order of vanishing $k$ at one and a rule for reflection. The question is whether a polynomial of length $n$ with coefficients in $\{-1,1\}$ can meet the request. Start with [Definitions.lean](Arithmetic/Definitions.lean) for the two tests.

* [Theorem 1](Arithmetic/Paper.lean) is `Arithmetic.Paper.one`. In every sufficiently large block, the existence of a sign word of order at least $k$ forces success of the outer test. Success in the smaller box implies exact order $k$. Each successful integer class in this smaller box has at least $\exp(X^\epsilon)$ exact witnesses, with both reflections excluded if the request is unrestricted. The quantifiers cover all allowed thresholds $a$.
* [Theorem 2](Arithmetic/Paper.lean) is `Arithmetic.Paper.two`. The full tests use $a=\epsilon$. Count a length once if there is any request on which the outer test succeeds and the inner test fails. The count is at most $X^{1/8+o(1)}$ in a block and through a growing cutoff. The result also controls holes below the unrestricted maximum.
* The [guide](GUIDE.md) maps the definitions, two propositions and supporting arguments to the source files. The [finite projects from Version 1](../README.md) remain available for smaller, separate checks.

## Reproduce the release check

Run the following commands in this directory with Python 3.11 or later. No third-party Python packages are needed. Keep scratch and archives outside the proof package. Work from an extracted copy of the exact release with the original line endings.

**Windows x86-64.** Choose a short, writable scratch path with at least 7 GiB free in addition to the archives. The [archive helper](archives.py) prints the expected SHA-256 digests, names and URLs. Only the download option contacts the network. Omit the download if all archives are already present.

```powershell
$base = Join-Path $HOME 'lean-archives'
$temp = [System.IO.Path]::GetTempPath()
python -I -B -X utf8 archives.py --list
python -I -B -X utf8 -u archives.py --download $base
if ($LASTEXITCODE -ne 0) { throw 'Check the archive cache' }
python -I -B -X utf8 -u rebuild.py --archives $base --scratch $temp
if ($LASTEXITCODE -ne 0) { throw 'Proof check failed' }
```

This route verifies 3279 files, restores the pinned Lean and Mathlib environment and compiles the project from source with one Lean worker. It uses no earlier project objects. The temporary files are removed on exit.

**Existing Lean installation.** Supply the exact Lean 4.19.0 executable and a built copy of the pinned Mathlib revision and dependencies. Obtain the [external theorem archive](INPUTS.md) from the listed source, or use `python -I -B -X utf8 archives.py --pnt-only --download ARCHIVE_DIRECTORY`. Replace the capitalized paths with the actual locations.

```text
python -I -B -X utf8 -u rebuild.py --lean LEAN_EXECUTABLE --mathlib MATHLIB_DIRECTORY --pnt ARCHIVE_DIRECTORY/pnt.zip --scratch TEMP_DIRECTORY
```

The package root defaults to `.lake/packages` under Mathlib. Supply `--packages DIRECTORY` if needed. This route uses the existing library objects. The Windows archive route was used for the supplied transcript.

**Short checks.** Append `--check-only` to check hashes and the source import graph without compiling. On the native route only `--pnt` is needed for this option. Use `--prepare-only` with the normal build arguments to check the compiler and library layout as well. Both options stop before the proof run.

## Reading the result

The [input list](inputs.sha256) identifies the project sources and pinned tools. [Audit.lean](Audit.lean) imports the proofs and requests named axiom profiles. [Replay.lean](Replay.lean) checks selected dependencies and exclusions. It then replays the logical declarations and their dependencies in a new kernel environment, comparing their types, bodies, declaration kinds and universe parameters. The only allowed axioms are propositional extensionality, choice and quotient soundness.

| Recorded check | Count |
| --- | ---: |
| Project source modules, including earlier lab proofs | 505 |
| External prime number theorem modules compiled from source | 10 |
| Declarations in the [statement index](statements.tsv) | 3324 |
| Indexed declarations with a reference to the paper | 691 |
| Named axiom profiles | 97 |
| Dependency checks | 72 |
| Logical root occurrences, including support modules | 7837 |
| Distinct logical roots | 7826 |
| Declarations checked with dependencies | 78627 |
| Direct dependency edges | 2345492 |

Lean can generate the same equation theorem in several modules. The replay compares the type, body, declaration kind and universe parameters of each occurrence with the declaration it rechecks. Eleven repeated occurrences account for the difference between the two root counts.

The driver traces the graph again, checks reachability and compares the permitted axioms and required or excluded steps for each selected proof. It also computes an axiom profile for **every** name in the statement index. To retain both tables, add `--audit-dir NEW_DIRECTORY` to a full run. Choose a new directory outside these sources with an existing parent. The outputs are `closure.tsv` for direct dependencies and `axioms.tsv` for profiles, including one column for each allowed axiom. The latter file has SHA-256 `fd66e18647b1e21240622884fcb543ec6cbb0a7a455e7e379c1dd825688bf65c` in the recorded run.

The recorded verification used two stages. The clean build compiled all 515 modules. After the first kernel check, writing the graph exceeded the interpreter stack. The revised driver writes 256 rows at a time and checks repeated declarations explicitly. The complete replay and graph check used the same compiled files after verifying their hashes. The time at the end of the record covers restoration and replay. The commands above perform a fresh build and run the corrected driver directly.

Check the exit status and the final messages about kernel acceptance and rehashing all inputs. Times and the order of independent declarations can differ. The counts measure the verification run. They include library material. The [paper-level check](../../verify.py) compares the record, examples, hashes and mathematical text separately.

OpenAI Codex carried out the formalization and release checks in separate AI sessions. [alext512](https://github.com/alext512), founder and research director of [Alext512's Research Lab](https://github.com/alext512/research-lab), set the priorities and organized the project. No human peer review is claimed. [CC0 1.0](../../LICENSE) applies to original contributions to the extent permitted. External work retains its own terms.
