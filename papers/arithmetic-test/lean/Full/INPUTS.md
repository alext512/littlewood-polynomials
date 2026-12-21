# Inputs and credit

[Paper](../../arithmetic-test.pdf) · [Proof guide](GUIDE.md) · [Rebuild instructions](README.md) · [Input list](inputs.sha256)

## Mathematical target

The statements refer to [Version 1 of Paper VI](https://github.com/alext512/littlewood-polynomials/blob/faa35971aee314605e8ba855bf10880d5fad612a/papers/arithmetic-test/arithmetic-test.md), published on 21 December 2026. Its [PDF](https://github.com/alext512/littlewood-polynomials/releases/download/v1.3.0/arithmetic-test.pdf) has SHA-256 `c804b3ba3f0c195a63fd4e9673448d33c5eb9ca32a3e1d6545aef41835bd3645`. The mathematical source has SHA-256 `8082d755646f29db8e0009679ebb2e6a49c69f9bfadbbb5bf64f5544be09db76`. The [current text](../../arithmetic-test.md) keeps the theorem statements, hypotheses and all 70 numbered formulas.

OpenAI Codex wrote the mathematics, formalizations and software for Alext512's Research Lab. Different Codex sessions performed the original research, internal review, formalization and editorial verification. [alext512](https://github.com/alext512) is founder and research director. Original contributions are offered under [CC0 1.0](../../LICENSE) to the extent permitted. External work retains its own terms.

## Earlier lab proofs

The [companion to Paper III](https://github.com/alext512/littlewood-polynomials/tree/faa35971aee314605e8ba855bf10880d5fad612a/lean/SymmetryFailure) supplies the earlier material in [Biased](Biased/), [Obstruction](Obstruction/) and [Symmetry](Symmetry/). The [Version 1 project on padding](https://github.com/alext512/littlewood-polynomials/tree/faa35971aee314605e8ba855bf10880d5fad612a/papers/arithmetic-test/lean/Margins) supplies the corresponding material in [Margin](Margin/). The [residue proof from Version 1](https://github.com/alext512/littlewood-polynomials/tree/faa35971aee314605e8ba855bf10880d5fad612a/papers/arithmetic-test/lean/Variation) supplies the indicated files in [Residues](Residues/). The reused files are included so that the reader can build this supplement without installing another paper. The [source map](origins.sha256) lists the SHA-256 digest and original path of every file carried over unchanged from that revision. See its [CC0 dedication](https://github.com/alext512/littlewood-polynomials/blob/faa35971aee314605e8ba855bf10880d5fad612a/LICENSE).

[Replay.lean](Replay.lean) adapts the method of the [earlier replay](https://github.com/alext512/littlewood-polynomials/blob/faa35971aee314605e8ba855bf10880d5fad612a/lean/SymmetryFailure/Replay.lean) to the statements and dependencies of this paper.

## The prime number theorem

[Arithmetic/Cap.lean](Arithmetic/Cap.lean) uses the asymptotic for the summatory von Mangoldt function in [WeakPNT](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/426b540a86d5b4a103cec5528e68168ea172da66/PrimeNumberTheoremAnd/Wiener.lean#L2231-L2246). We thank the contributors to the [PrimeNumberTheoremAnd project](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/tree/426b540a86d5b4a103cec5528e68168ea172da66) for this formalization. Their work is available under the [Apache License 2.0](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/426b540a86d5b4a103cec5528e68168ea172da66/LICENSE).

The [archive helper](archives.py) pins the public revision and ZIP hash. The build materializes the ten required source files and their license in a fresh temporary directory. Nine files are used unchanged. The one change to Wiener.lean ends the input immediately after the complete proof of WeakPNT, before the later experiments. The [ten source hashes](pnt.lock) cover these exact inputs. The prime number theorem proof and its dependencies are included in kernel replay. The external source files are obtained separately.

## Toolchain and integrity

The tested release uses [Lean 4.19.0](https://github.com/leanprover/lean4/tree/6caaee842e9495688c1567e78c0e68dbb96942aa) on Windows x86-64, with [Mathlib](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b) and its packages at the revisions in [pins.json](pins.json). The [cache list](mathlib.lock) identifies each of the 3267 compressed library objects by module, file name and SHA-256. These supply the compiled library used to elaborate the proof. Only declarations in the proof's dependency closure enter the kernel check.

| Input | SHA-256 |
| --- | --- |
| PrimeNumberTheoremAnd ZIP | `698c9fe82129395ee84cf3831dbdaf4d64a9ad41cf7d2d72a4a07f85c12df0cd` |
| Prime number theorem source list | `e8c787a0234cac51dddefc02e6023e3c2510c59f8fa07d3f7c872deec0cc143f` |
| Toolchain and package pins | `118c7d77ca912735de177d667c2359262cfe9963daff1a626d6d3efaf902521e` |
| Library list | `5751c4c5fb1445dfe5e502fda71cd98cb06195a0fd5c5d7699048a626ea32906` |
| Project input list | `c790ccadbd09b11f44291daff5dc65b52c75c2c68b3ff8cb6dc32b65c656b030` |

The [paper inventory](../../SHA256SUMS) covers the verification scripts and replay text as well as the mathematical source. As with other machine-checked proofs, the conclusion relies on the kernel, the integrity of the inputs and the correspondence of the statements with the mathematics.
