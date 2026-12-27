# Lean proofs for Littlewood XII

[Paper](../remainder-rounding.pdf) · [Theorem guide](GUIDE.md) · [Bit costs](COST.md) · [Sources and credit](INPUTS.md) · [Paper inventory](../SHA256SUMS)

To compare the mathematics with the code, start in the [guide](GUIDE.md). It distinguishes the finite tests from the eventual estimates, explains the reflection conventions and describes the data needed by one sign query. The [cost note](COST.md) separates resource bounds in Lean from the use of standard algorithms in the bit-time argument.

## Reproducing the proof checks

Use Python 3.11 or later with the standard library. Work in the `lean` directory of a fresh extraction with the original line endings. Check the paper inventory and the archive digest against a separately supplied digest before running code. The scripts use one Lean worker. Keep the archives and outputs outside the paper. Allow several hours for a full build and replay.

**Pinned Windows environment.** Use x86-64 Windows, short paths and at least 9 GiB of free space beyond the archives. The [archive helper](archives.py) lists the expected hashes and URLs. Only `--download` requests files from the network. Omit that command if the cache is already populated.

~~~powershell
$cache = Join-Path $HOME 'lean-archives'
$out = Join-Path $HOME 'xii-proof'
python -I -B -X utf8 archives.py --list
python -I -B -X utf8 -u archives.py --download $cache
if ($LASTEXITCODE -ne 0) { throw 'Check the archive cache' }
python -I -B -X utf8 -u rebuild.py --archives $cache --out $out
if ($LASTEXITCODE -ne 0) { throw 'Proof check failed' }
~~~

Choose a **new** output directory with an existing parent. The [offline driver](rebuild.py) checks 3,279 external files, restores the compiler, checks the library objects and compiles the four Mathlib additions from the pinned sources. It materializes the ten prime-number theorem files with their license. It compiles each of the 764 distinct proof modules once and checks the two logical closures independently. It leaves the objects and evidence in the output directory.

**Existing installation.** Supply the exact Lean executable and a built copy of the Mathlib revision and dependencies in [pins.json](pins.json), including the four additional modules. The paths in capitals below stand for local files or directories. If needed, use `python -I -B -X utf8 archives.py --pnt-only --download ARCHIVE_DIRECTORY` to obtain the pinned prime-number theorem archive.

~~~text
python -I -B -X utf8 -u rebuild.py --lean LEAN_EXECUTABLE --mathlib MATHLIB_DIRECTORY --pnt ARCHIVE_DIRECTORY/pnt.zip --out NEW_DIRECTORY
~~~

By default packages are read under `.lake/packages` in Mathlib. Use `--packages DIRECTORY` for a different root. This option relies on the existing installation's library objects. Only the archived Windows route checks the exact 3,267 object hashes in [objects.lock](objects.lock). Both routes require the same Lean commit, Mathlib manifest, supplementary sources and logical results.

**Short checks.** To check the project input hashes, both import graphs and the indexed declarations without Lean, use `python -I -B -X utf8 rebuild.py --pnt ARCHIVE_DIRECTORY/pnt.zip --check-only`. Replacing `--pnt ARCHIVE_DIRECTORY/pnt.zip` by `--archives ARCHIVE_DIRECTORY` checks the Windows archives too. Using `--prepare-only` with the full arguments stops after the compiler and library layout checks. These modes do not verify the proofs. A full run always starts with a new output directory.

## Reading the evidence

[inputs.sha256](inputs.sha256) lists the sources, statement indexes and locks. The paper's [SHA256SUMS](../SHA256SUMS) also covers the driver, inputs list and guides. The projects use different audit roots. Their 181 common modules have one source and are compiled once in the same run. Counts of logical declarations overlap.

| Check required by the driver | A–B | C–E |
|---|---:|---:|
| [A–B modules](AB.txt) and [C–E modules](CE.txt), including external proof sources | 300 | 645 |
| [A–B index](AB.tsv) and [C–E index](CE.tsv) | 1,414 | 1,756 |
| Named `#print axioms` reports | 48 | 1,756 |
| Required and excluded dependency tests | 20 | 115 |
| Logical root occurrences | 5,227 | 8,562 |
| Distinct root names | 5,221 | 8,552 |
| Declarations in the transitive closure | 75,277 | 79,160 |

* [Audit](Audit.lean), [SignReserve.Audit](SignReserve/Audit.lean) and [LocalXII.Audit](LocalXII/Audit.lean) print definitions, signatures and axiom profiles. The three transcripts must match [statements.sha256](statements.sha256) after normalizing line endings, removing trailing spaces and ending with one line feed. The A–B index includes 1,220 named local declarations and 194 selected supporting names. The C–E index includes all named theorems of `SignReserve` and `LocalXII`. The indexes identify many more declarations than the subset chosen for display.
* [The A–B inspector](Replay.lean) and [the C–E inspector](LocalXII/Replay.lean) run separately from the proof modules. They compare the loaded project modules, indexed declaration owners and kinds, repeated root occurrences and selected proof dependencies. Each starts from all logical roots in its own closure. Any project axiom or unsafe or partial dependency fails the check. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound` with their types and universe parameters from Lean's `Init`.
* Each inspector replays its closure in an empty kernel environment and compares declaration types, universe parameters, bodies and kinds. The kernel generates three further operations with `Quot`. Hence the number of replay entries is three less than the number of declarations compared in each closure. The driver uses `-j1 --trust=0 -DwarningAsError=true`.
* The driver exports the graph for each replay, recomputes transitive axiom profiles, compares the printed results and rechecks the specified dependencies and exclusions. See `AB` and `CE` in the output directory for `replay.txt`, `closure.tsv` and `axioms.tsv`. The normalized statement transcripts are under `statements`. A full run writes `verified.json` only after both replays, the graph comparisons and the final integrity checks have succeeded.

The Python checks one directory above exercise five finite examples. They are separate from this build and from the proof of the mathematical example in Part C §6.
