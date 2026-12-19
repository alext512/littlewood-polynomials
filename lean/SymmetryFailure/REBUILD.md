# Rebuilding the symmetry disproof

This directory is a standalone Lean project for the failure of symmetry at maximum order. Keep LF line endings and the relative directory structure. [SHA256SUMS](SHA256SUMS) enumerates every file except itself. The [verification log](logs/verify.log) and [independent test log](logs/check.log) record the successful commands. The scripts use Python 3.11 or later with only its standard library. They perform no network access. The Lean code was checked with Lean 4.19.0 (commit `6caaee842e94`) and Mathlib at `c44e0c8ee63ca166450922a373c7409c5d26b00b`. Use a fresh project directory and run commands from here.

To check all distributed file digests from this directory on a system with GNU coreutils, run `sha256sum -c SHA256SUMS`. With Python on any supported platform, the following performs the same digest comparison.

```sh
python -I -B -X utf8 -c "from hashlib import sha256; from pathlib import Path; import sys; bad = [row[66:] for row in Path('SHA256SUMS').read_text().splitlines() if sha256(Path(row[66:]).read_bytes()).hexdigest() != row[:64]]; print('Mismatches', bad); sys.exit(bool(bad))"
```

## Native build with installed dependencies

Put the pinned Lean executable on PATH. Set `MATHLIB` to a built Mathlib checkout at the pinned revision. For example, from a POSIX shell with this variable set run

```sh
python3 -I -B -X utf8 check.py
python3 -I -B -u -X utf8 verify.py --mathlib "$MATHLIB"
```

The optional `--scratch` parameter takes an existing writable directory. Only a temporary subdirectory is used. All Lean commands use one worker with `--trust=0`. The builds treat warnings as errors.

With a native installation, `--mathlib` must point to the source root, with `lake-manifest.json`, `lean-toolchain` and compiled objects in `.lake/build/lib/lean`. Use the default `.lake/packages` layout or pass `--packages` to specify the package parent. An existing pinned Mathlib checkout can build the needed roots with the following command from its own directory.

```powershell
lake build Mathlib.Data.Nat.Choose.Basic Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Tactic.Ring Mathlib.Algebra.Polynomial.Div Mathlib.Algebra.CharP.Lemmas Mathlib.Algebra.Field.ZMod Mathlib.Data.Finset.Powerset Mathlib.Tactic.Linarith Mathlib.Data.Real.Basic Mathlib.Data.Nat.Factorization.Basic Mathlib.Analysis.SpecialFunctions.Complex.Log Mathlib.Analysis.SpecialFunctions.Log.Basic Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Tactic.Positivity Mathlib.Tactic.FieldSimp Mathlib.Tactic.NormNum Mathlib.Tactic.GCongr Mathlib.Analysis.SpecialFunctions.ExpDeriv Mathlib.Analysis.Complex.RealDeriv Mathlib.Analysis.Calculus.MeanValue Mathlib.Algebra.GeomSum Mathlib.LinearAlgebra.Vandermonde Mathlib.Data.Nat.ModEq Mathlib.RingTheory.Coprime.Lemmas Mathlib.Data.Nat.Log
```

Use a setup where all package sources and any build-time dependencies are available. The project verifier neither installs packages nor runs Lake. Without the Windows archives, omit `--archives`. In that case the native verifier checks the toolchain identifier, package manifest and project certificate, and takes the installed compiler and Mathlib objects as inputs. Use the archive route below for the full check of external bytes.

## Rebuild with the exact archived Windows dependencies

Set the environment variable `LEAN_ARCHIVES` to the directory of input archives described below and `LEAN_SCRATCH` to an existing short, writable temporary directory with at least 6 GiB free. Use Windows x86-64 and PowerShell. No Lean installation is needed for this route.

```powershell
python -I -B -X utf8 check.py
if ($LASTEXITCODE -ne 0) { throw 'Regression failed' }
python -I -B -u -X utf8 rebuild-windows.py --archives $env:LEAN_ARCHIVES --scratch $env:LEAN_SCRATCH
if ($LASTEXITCODE -ne 0) { throw 'Verification failed' }
```

The script verifies the original 11 ZIP hashes and every listed Mathlib cache file **before** extraction. It unpacks the compiler, Mathlib and packages into a new temporary directory, skips one documentation symlink in Batteries, loads the verified cache using leantar and checks the requested import files. It builds all 82 local modules in a fresh directory, checks the named results and replays all logical roots. Temporary files are released when the run exits. If saving the transcript in PowerShell, use `2>&1 | Tee-Object -FilePath 'full.log'` on the Python command and keep the exit-code check.

For a faster check of the archive inventory alone add `--hash-only`. Use `--prepare-only` to test extraction and the dependency layout alone. Neither option verifies the theorems.

### Public inputs for another machine

Place the following public ZIPs under a single directory, with no renaming of files inside the ZIPs. [pins.json](pins.json) gives the expected digests, package names, source URLs, commits and manifest hashes. The local verification uses the exact bytes recorded. An archive regenerated differently by its host may require the native route above.

| Name | Public origin |
| --- | --- |
| `lean.zip` | [Lean 4.19.0 for Windows x86-64](https://github.com/leanprover/lean4/releases/download/v4.19.0/lean-4.19.0-windows.zip) |
| `leantar.zip` | [leantar 0.1.15 for Windows x86-64](https://github.com/digama0/leangz/releases/download/v0.1.15/leantar-v0.1.15-x86_64-pc-windows-msvc.zip) |
| `mathlib.zip` | [Mathlib v4.19.0](https://codeload.github.com/leanprover-community/mathlib4/zip/refs/tags/v4.19.0) |
| `<name>.zip` for the eight other packages | For each entry in `packages` other than mathlib, use `https://codeload.github.com/<owner>/<repository>/zip/<rev>`. The owner and repository follow github.com in the package URL. |

Under that same directory place `lt/<name>.ltar` for each entry of [cache.sha256](cache.sha256). The source is `https://lakecache.blob.core.windows.net/mathlib4/f/<name>.ltar`. The 2,064 listed cache objects correspond to the imports calculated by Mathlib's `Cache.Hashing`. The scripts do not contact these hosts.

## Verification sequence

1. Rehash all 86 entries in [inputs.sha256](inputs.sha256). They include the 82 Lean modules, the compiler pin, [dependency lock](pins.json), [verifier](verify.py) and [replay](Replay.lean). The directory manifest `SHA256SUMS` covers every file except itself.
2. Build each module in order with the pinned compiler and a fresh object directory. Check all 490 named axiom profiles in [Audit.lean](Symmetry/Audit.lean). Treat any proof placeholder or nonstandard axiom as an error.
3. In a separate Lean process check 21 dependency lists. Follow the two original conjectures, ordinary moment table, realization, parity, three stencils, periodic descent, profile sizes, lower frequency bound and the distinct scope of the 87-digit example. All three top-level module trees are included in replay.
4. Traverse all logical constants of the proof modules, continuing through their dependencies. Exclude nonlogical compiler entries as roots and reject any use of unsafe, partial or nonstandard axiomatic declarations. Check the three axiom signatures against a fresh import of `Init`. Start an empty kernel environment and replay in module order, with the three companion quotient primitives generated along with `Quot`. Verify every resulting type and universe parameter list. Recheck all certificate digests after replay.

The proof relies on the pinned Lean kernel and its standard axioms `propext`, `Classical.choice`, and `Quot.sound`, working implementations of the compiler and verification tools, file integrity, and interpretation of the theorem statements. Kernel replay checks the logical dependencies, including the ones from cached Mathlib files. It does not rebuild all of Mathlib from source.

## Independent tests

Run `python -I -B -X utf8 check.py` from the same directory. The [independent script](check.py) recomputes the first length, both ends of a progression and the shorter length, enumerates residue patterns with ordinary powers, and inverts cyclic differences directly at small orders. It compares determinant expansions with direct products, checks 261 integer shift cases, and sums all 4,096 modes in a four-site example exactly in the ring `ℤ[Y]/(Y^32+1)`. It requires no large tables or sign enumeration at the constructed length. It uses no third-party package.
