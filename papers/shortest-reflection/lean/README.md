# Lean proofs for reflection at the shortest length

[Paper V](../shortest-reflection.pdf) · [Reproduction guide](../README.md) · Version 2

The [integrated project](Full/README.md) contains the proofs of Theorems 1, 2, 3 and 7 and Lemmas 4, 5 and 6. Start with the [guide](Full/GUIDE.md) to compare the formal statements with the text or the [rebuild instructions](Full/README.md) to check the proofs. [Inputs and credit](Full/INPUTS.md) identifies earlier proofs, external tools and source revisions.

## Smaller projects retained from Version 1

## What the two proofs establish

| Project | Modules | Named axiom checks | Dependency checks | Replayed types |
| --- | ---: | ---: | ---: | ---: |
| [Doubling](Doubling/Reflection/Targets.lean) | 29 | 216 | 27 | 10,852 |
| [CriticalBlock](CriticalBlock/Block14/Decisive.lean) | 19 | 107 | 20 | 4,817 |

### Theorem 1 and the quadratic correction

[Reflection.Possible](Doubling/Reflection/Lengths.lean) uses integer coefficients equal to $\pm1$ on $0\le j<n$, with $n>0$. Its flags require exact order or a lower bound, and prescribed sign $(-1)^r$ or no restriction. [Reflection.doubling](Doubling/Reflection/Double.lean) appends the signed reversal and doubles moment $r$ under the lower-order vanishing hypothesis.

[Reflection.at_product](Doubling/Reflection/Targets.lean) instantiates the product in (3) and the scale $D=3^{38587+6}$. Unfold `Result` to see its inputs.

* The residue and upper bound in (11), the dyadic multiplicity test and the divisibility of each short competitor by the requisite odd prime powers in §6.
* At $N$, the divisibility and zero sums on triples at the lowest request. For the upper bound on the maximum there is a further difference-divisibility hypothesis at $H_3+1$. The formal [obstruction](Doubling/Reflection/Obstruction.lean) derives the triple shapes and the contradiction with positive reflection.
* An exact witness at $N$ for each request in the interval, with negative reflection for odd requests. This supplies attainment.

The conclusion includes the four minima (4), the maximum and the count of 1,093 failures. [Reflection.at_scale](Doubling/Reflection/Application.lean) checks the correction of §§15–16. It needs a negatively reflected integral input, vanishing lower projections in the indicated triples, the representation and residue hypotheses on the second moment, and [freedom to make the specified changes](Doubling/Reflection/Freedom.lean). It gives a single allowed change with its mate preserving symmetry and the lower projections, with final projected peak at most $12c$. For readers matching identifiers, `eq12`, `eq32`, `eq34` and `eq35` correspond to (15), (35), (37) and (38).

[Named checks](Doubling/Reflection/Audit.lean) · [Inventory](Doubling/inputs.sha256) · [Run record](Doubling/replay.txt)

### Critical row of Theorem 2

[Block14.minima](CriticalBlock/Block14/Decisive.lean) proves that the first positive multiplier of the rotated **block test** is three without a symmetry constraint and four under either sign separately or with their union. It computes $w=\min(R,62-R)$ with $R=14h\bmod62$ and assumes only that the cap function has first four values $1,2,4,5$. See the [definitions](CriticalBlock/Block14/Model.lean) and [five explicit blocks](CriticalBlock/Block14/Exhibits.lean).

A modular block has the prescribed 31 parities, the cap and the fourteen congruences for $0\le b<14$. A passing block also has integer sum zero. At $h=3$ the positive modular test leaves two possibilities. [Both are excluded](CriticalBlock/Block14/Balance.lean) because their sums are $62$ and $-62$. The formal test excludes both reflection signs without needing a census of all unrestricted blocks.

[Named checks](CriticalBlock/Block14/Audit.lean) · [Inventory](CriticalBlock/inputs.sha256) · [Run record](CriticalBlock/replay.txt)

The analytic bounds, derivation of the arithmetic hypotheses for actual words, sign realization and global conclusions remain in the paper. The full table and the four-block count use [the Python calculation](../blocks31.py). Neither Lean project proves the entire manuscript.

## Rebuild with an installed toolchain

The two verifiers run offline. They use Python 3.11 or newer, [Lean 4.19.0](https://github.com/leanprover/lean4/releases/tag/v4.19.0) with commit prefix `6caaee842e94` on `PATH` and a built checkout of [Mathlib at c44e0c8](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b). Use the exact revision `c44e0c8ee63ca166450922a373c7409c5d26b00b`, its unchanged `lake-manifest.json` with LF line endings and all eight dependencies at the revisions in [pins.json](Doubling/pins.json). Compiler and library files are external inputs.

Use Mathlib's ordinary compiled cache or, from the pinned Mathlib checkout with its package sources in place, build the needed imports. This preparation is separate from verifying the paper.

```sh
lake build Mathlib.Algebra.BigOperators.Group.Finset.Basic Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Algebra.CharP.Lemmas Mathlib.Algebra.Field.ZMod Mathlib.Algebra.GeomSum Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Algebra.Polynomial.Coeff Mathlib.Algebra.Polynomial.Degree.Domain Mathlib.Algebra.Polynomial.Degree.Operations Mathlib.Algebra.Polynomial.Eval.Coeff Mathlib.Data.Int.ModEq Mathlib.Data.Nat.Choose.Sum Mathlib.Data.Nat.Factorization.Basic Mathlib.Data.Nat.ModEq Mathlib.Data.Nat.Totient Mathlib.Data.Real.Basic Mathlib.Data.ZMod.Basic Mathlib.Tactic.Linarith Mathlib.Tactic.LinearCombination Mathlib.Tactic.NormNum Mathlib.Tactic.Positivity Mathlib.Tactic.Ring
```

In this `lean` directory, replace `MATHLIB` by the Mathlib source root and `SCRATCH` by an existing writable directory. Use short paths on Windows. The commands compile the proof sources into fresh temporary directories. The default package root is `MATHLIB/.lake/packages`. Use `--packages` if that directory is elsewhere. The scripts look for `.lake/build/lib/lean` under Mathlib and each package.

```sh
python -I -B -X utf8 Doubling/verify.py --mathlib "MATHLIB" --scratch "SCRATCH"
python -I -B -X utf8 CriticalBlock/verify.py --mathlib "MATHLIB" --scratch "SCRATCH"
```

The Python driver checks each source inventory, the toolchain identifier, the package manifest and the exact names printed by `#print axioms`. It builds with `--trust=0` and warnings as errors. Each `Replay.lean` checks selected dependency lists, traverses the proof's logical dependencies and checks them in an empty Lean kernel environment. Only `propext`, `Classical.choice` and `Quot.sound` are allowed as axioms, with types checked against `Init`. Nonlogical compiler entries are excluded as roots. Unsafe or partial declarations in the proof closure are rejected. The verifier then compares resulting types and rechecks the input files.

The recorded runs used CPython 3.11.9 and 64-bit Windows. The commands above use the installed compiler and Mathlib objects. They do not authenticate the installed binaries, fetch archives or rebuild all of Mathlib. The optional `--archives` argument concerns specific archive byte hashes in the pins and is unnecessary for this route. Reproduction relies on a working Lean kernel, compiler and supporting tools and on the stated correspondence between mathematics and Lean. The transcripts provide evidence for comparison. Only running the two commands rechecks the proofs.
