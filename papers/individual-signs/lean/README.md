# Which moments does the sign change preserve?

[Paper VII](../individual-signs.pdf) · [Proof sources](Transport/Transport) · [Audit](Transport/Transport/Audit.lean) · [Replay](Transport/Replay.lean) · [Transcript](Transport/replay.txt)

The proof checks a finite part of the construction with symbolic dimensions and integer values. It addresses how signs change moments once the sites and their indexing have been supplied. The paper proves that its particular construction supplies them.

| In the paper | Lean entry | What it proves |
| --- | --- | --- |
| (10) | [eq10](Transport/Transport/Powers.lean#L56) | Alternating cancellation below degree $\binom d2$ for arbitrary integer digit values and coefficients, including a constant term. |
| (12) | [eq12](Transport/Transport/Displacement.lean#L15) | The sum of squared displacements equals the difference of the two indicated quadratic sums. Only the identity has zero displacement. |
| (13) | [eq13](Transport/Transport/Motion.lean#L26) | Removing the identity from a moving family with its given affine reading leaves the required signed contribution from one copy. |
| Simultaneous transfer | [word_transfer](Transport/Transport/Transfer.lean#L56) | Under the layout hypotheses with $k+1<\binom d2$, one choice of signs works through degree $k+1$. |
| Translated copies | [through_leading and template_exact](Transport/Transport/Template.lean#L62) | Given zero lower moments, the leading moment is multiplied by the number of copies. A nonempty family preserves exact order when the input has exact order $k+1$. |

[Layout and Fits](Transport/Transport/Sites.lean#L17) specify odd source weights, affine readings on the orbits and moving families, origins, destinations and separation. Two different addresses must land in **different orbits**. Distinct individual points alone would allow conflicting orientation requirements. [Indexing](Transport/Transport/Transfer.lean#L25) supplies a bijection from the sites onto the positions of the word and proves agreement of their coordinates.

These proofs assume that data. The construction of the template and sites, actual digit decoder, short length, cyclotomic estimates, central lift, Python implementation and bit cost all remain outside this verification. Neither Theorem 1 nor Theorem 2 is fully formalized here.

## Replaying the proof

Install Python 3.11 or later and [Lean 4.19.0](https://github.com/leanprover/lean4/releases/tag/v4.19.0) with commit prefix `6caaee842e94` on `PATH`. Use [Mathlib at c44e0c8](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b), its unchanged LF `lake-manifest.json` and the eight package revisions in [pins.json](Transport/pins.json). The compiler and library files are external. Use Mathlib's compiled cache or build these imports from the Mathlib root after preparing the packages.

```sh
lake build Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Algebra.Order.BigOperators.Ring.Finset Mathlib.Data.Finset.Max Mathlib.Data.Fintype.BigOperators Mathlib.Data.Fintype.Perm Mathlib.Data.Fintype.Prod Mathlib.Data.Fintype.Sigma Mathlib.Data.Fintype.Sum Mathlib.Data.Int.Basic Mathlib.Data.Nat.Choose.Basic Mathlib.Data.Nat.Choose.Sum Mathlib.GroupTheory.Perm.Sign Mathlib.Tactic.Ring
```

From this `lean` directory, replace `MATHLIB` with the Mathlib source root and `SCRATCH` with a writable directory that already exists. The script looks for compiled libraries in `.lake/build/lib/lean` under Mathlib and each package. Use `--packages` if the package root differs from `MATHLIB/.lake/packages`. Use short paths on Windows.

```sh
python -I -B -X utf8 Transport/verify.py --mathlib "MATHLIB" --scratch "SCRATCH"
```

The recorded run used CPython 3.11.9 on 64-bit Windows. The driver checks [16 input hashes](Transport/inputs.sha256), the toolchain identifier, the package manifest and all 99 named axiom profiles. It builds 12 modules with `--trust=0` and warnings as errors in a temporary directory. The replay checks 23 selected dependency lists and rechecks the closure of 180 logical roots in an empty Lean kernel environment. It verifies 6,377 types. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`, checked against Lean's `Init`.

The command runs offline. It assumes working compiler and library installations. The optional `--archives` flag checks a specified collection of Windows archives against the pinned hashes. The ordinary paper verifier checks the recorded transcript. Running the command here checks the formal proofs again. The correspondence between the article and the formal statements remains a separate mathematical judgment.
