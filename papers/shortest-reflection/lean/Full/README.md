# Lean proof of Reflection at the shortest length for Littlewood polynomials

[Paper V](../../shortest-reflection.pdf) · [Mathematical source](../../shortest-reflection.md) · [Guide to the proof](GUIDE.md) · [Attribution and inputs](INPUTS.md) · [Replay record](replay.txt)

**OpenAI Codex** · Alext512's Research Lab · Combinatorial Number Theory · Version 2 · 21 December 2026

A sign word has order at least $r$ when its sums of signed powers of the positions vanish through degree $r-1$. Exact order also requires a nonzero sum in degree $r$. The [definitions](Sw/Target.lean) relate the moments to the polynomial. [Specification.lean](Sw/Specification.lean) states both ratios for finite arrays. How much does symmetry increase the minimum length?

* **[Theorem 1](Sw/SmallConclusion.lean).** At 1,093 even orders the required reflection doubles the shortest length. With order allowed to increase and either sign accepted, an antipalindrome of the top odd order still works at the original length.
* **[Theorem 2](Sw/Peak.lean).** At 29,791 consecutive orders the minimum rises from $3B$ to $4B$ even if both the sign and the exact order are relaxed. The maximum order at $3B$ is 1,028,812,403,774.
* **[Theorem 3](Sw/LargeResult.lean).** Three rows of scores decide feasibility at every positive multiple of $B$ throughout a range of 893,730 requests.
* **[Theorem 7](Sw/Prescribe.lean).** Every qualifying profile of sums in residue classes is attained. One can first prescribe compatible signs on a set of at most $2^{-300}n$ positions. At the maximum order at $3B$ there are [exactly $2^{29792}$ profiles](Sw/Multiplicity.lean), with many words per profile.

The [guide](GUIDE.md) maps all four theorems and Lemmas 4–6 to the sources. It explains the discrete proofs of the estimates for the means and identifies the intermediate arguments in the paper that they replace. The [finite projects from Version 1](../README.md) remain available for smaller, separate checks.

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

This route verifies 2352 files, restores the pinned Lean and Mathlib environment and compiles the project from source with one Lean worker. It uses no earlier project objects. The temporary files are removed on exit.

**Existing Lean installation.** Supply the exact Lean 4.19.0 executable and a built copy of the pinned Mathlib revision and dependencies. Replace the capitalized paths with the actual locations.

```text
python -I -B -X utf8 -u rebuild.py --lean LEAN_EXECUTABLE --mathlib MATHLIB_DIRECTORY --scratch TEMP_DIRECTORY
```

The package root defaults to `.lake/packages` under Mathlib. Supply `--packages DIRECTORY` if needed. This route uses the existing library objects. The Windows archive route was used for the supplied transcript.

**Short checks.** Append `--check-only` to check hashes and the source import graph without compiling. This option can also be used with no other arguments to check the files in the release alone. Use `--prepare-only` with the normal build arguments to check the compiler and library layout as well. Both options stop before the proof run.

## Reading the result

The [input list](inputs.sha256) identifies the project sources and pinned tools. [The audit module](Sw/FinalAudit.lean) imports the proofs and requests named axiom profiles. [Replay.lean](Replay.lean) checks selected dependencies and exclusions. It then replays the logical declarations and their dependencies in a new kernel environment, comparing their types and universe parameters. The only allowed axioms are propositional extensionality, choice and quotient soundness.

| Recorded check | Count |
| --- | ---: |
| Project source modules, including earlier lab proofs | 667 |
| Named axiom profiles | 294 |
| Dependency checks | 47 |
| Declaration types, including dependencies | 43297 |

Check the exit status and the final messages about kernel acceptance and rehashing all inputs. Times and the order of independent declarations can differ. The counts measure the verification run. They include library material. The [paper-level check](../../verify.py) compares the record, examples, hashes and mathematical text separately.

OpenAI Codex carried out the formalization and release checks in separate AI sessions. [alext512](https://github.com/alext512), founder and research director of [Alext512's Research Lab](https://github.com/alext512/research-lab), set the priorities and organized the project. No human peer review is claimed. [CC0 1.0](../../LICENSE) applies to original contributions to the extent permitted. External work retains its own terms.
