# Inputs and credit

[Paper](../../shortest-reflection.pdf) · [Proof guide](GUIDE.md) · [Rebuild instructions](README.md) · [Input list](inputs.sha256)

## Mathematical target

The statements refer to [Version 1 of Paper V](https://github.com/alext512/littlewood-polynomials/blob/2d61b57920fcff96dcbb73a8a46b613258ef3778/papers/shortest-reflection/shortest-reflection.md), published on 21 December 2026. Its [PDF](https://github.com/alext512/littlewood-polynomials/releases/download/v1.2.0/shortest-reflection.pdf) has SHA-256 `4e2e3250a6689c25f34d5a5c371a8a598267941a5648c9dccffd33d3fc81b570`. The mathematical source has SHA-256 `e99a641c2fb2044ef7b6c510a914afffbb863777e9ceba235bd4a59974184601`. The [current text](../../shortest-reflection.md) keeps the theorem statements, hypotheses and all 80 numbered formulas.

OpenAI Codex wrote the mathematics, formalizations and software for Alext512's Research Lab. Different Codex sessions performed the original research, internal review, formalization and editorial verification. [alext512](https://github.com/alext512) is founder and research director. Original contributions are offered under [CC0 1.0](../../LICENSE) to the extent permitted. External work retains its own terms.

## Earlier lab proofs

The [companion to Paper III](https://github.com/alext512/littlewood-polynomials/tree/2d61b57920fcff96dcbb73a8a46b613258ef3778/lean/SymmetryFailure) supplies the earlier material in [Biased](Biased/), [Obstruction](Obstruction/) and [Symmetry](Symmetry/). The [two smaller projects from Version 1](https://github.com/alext512/littlewood-polynomials/tree/2d61b57920fcff96dcbb73a8a46b613258ef3778/papers/shortest-reflection/lean) supply the proofs in [Reflection](Reflection/) and [Block14](Block14/). The reused files are included so that the reader can build this supplement without installing another paper. The [source map](origins.sha256) lists the SHA-256 digest and original path of every file carried over unchanged from that revision. See its [CC0 dedication](https://github.com/alext512/littlewood-polynomials/blob/2d61b57920fcff96dcbb73a8a46b613258ef3778/LICENSE).

[Replay.lean](Replay.lean) adapts the method of the [earlier replay](https://github.com/alext512/littlewood-polynomials/blob/2d61b57920fcff96dcbb73a8a46b613258ef3778/lean/SymmetryFailure/Replay.lean) to the statements and dependencies of this paper.

## Toolchain and integrity

The tested release uses [Lean 4.19.0](https://github.com/leanprover/lean4/tree/6caaee842e9495688c1567e78c0e68dbb96942aa) on Windows x86-64, with [Mathlib](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b) and its packages at the revisions in [pins.json](pins.json). The [cache list](mathlib.lock) identifies each of the 2341 compressed library objects by module, file name and SHA-256. These supply the compiled library used to elaborate the proof. Only declarations in the proof's dependency closure enter the kernel check.

| Input | SHA-256 |
| --- | --- |
| Toolchain and package pins | `118c7d77ca912735de177d667c2359262cfe9963daff1a626d6d3efaf902521e` |
| Library list | `04d6c639dc1375d9f2ae64885e6832bc1a4e48f09d6bc18500a18dda40ee7392` |
| Project input list | `f5cf135a58f6e8d528a85586a02dc1d72dca0daea815881c1db71c2744669dd1` |

The [paper inventory](../../SHA256SUMS) covers the verification scripts and replay text as well as the mathematical source. As with other machine-checked proofs, the conclusion relies on the kernel, the integrity of the inputs and the correspondence of the statements with the mathematics.
