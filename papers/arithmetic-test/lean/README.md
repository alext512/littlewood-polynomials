# Lean proofs for the arithmetic test

[Paper VI](../arithmetic-test.pdf) · [Source](../arithmetic-test.md) · [Reader's guide](../README.md)

The [integrated project](Full/README.md) contains the proof of Theorems 1 and 2, the propositions and the supporting results. Start with the [guide](Full/GUIDE.md) for the connection to the text or the [rebuild instructions](Full/README.md) to check the proof. [Inputs and credit](Full/INPUTS.md) identifies earlier proofs, external work and the exact source revisions.

## Smaller projects retained from Version 1

The two smaller projects check two steps in the written argument. One explains how extra sites give a margin in a box of real coefficients. The other shows how to adjust one residue sum without disturbing another. Neither proves Theorem 1 or Theorem 2 in full.

| Project | Modules | Named axiom checks | Dependency checks | Replayed types | Evidence |
| --- | ---: | ---: | ---: | ---: | --- |
| Margins | 16 | 129 | 19 | 14,396 | [Inventory](Margins/inputs.sha256) · [Audit](Margins/Margin/Audit.lean) · [Log](Margins/replay.txt) |
| Variation | 19 | 116 | 27 | 7,544 | [Inventory](Variation/inputs.sha256) · [Audit](Variation/Residues/Audit.lean) · [Log](Variation/replay.txt) |

The counts include dependencies. The projects are independent, so overlapping dependencies may occur in both.

## Padding and the first count, §§15–16

In namespace `Margin` take $N=n+2b$, $b>0$. Pad a vector $u$ of length $n$ and absolute values at most one with $b$ zeros at each end. The family of moment tests consists of unit complex phases with degree caps $D_i$. At phase one use $k-1$. At a retained root of order $d$ use $b_d$. Original moments of each phase must vanish **below** its cap. The conclusion preserves moments **through** the cap.

* [`linear_margin` and `eq37`](Margins/Margin/Bound.lean) use a real functional of form (36) normalized by $\sum_{j<N}|h_j|=N$. Write $C>0$ for the constant called `K` in Lean. The endpoint input is $\sum_i |P_i(0)|\le(C/b)\sum_{j<b}|h_j|$. The loss in (37) is at least $b/(N(1+C(1+\log N)))$. [`eq38`](Margins/Margin/Interior.lean) and [`eq39`](Margins/Margin/Upper.lean) give the intermediate inequalities under the small-loss hypothesis.
* [`inward`](Margins/Margin/Box.lean) needs the endpoint estimate uniformly and strict separation in the represented coordinates. In [`Readback.contracted`](Margins/Margin/Readback.lean), conjugation must permute the phases and preserve the caps. Strict separation is supplied for raw moments. Lean changes coordinates and returns a single vector in the box of radius $1-b/(NA)$ for $A\ge1+C(1+\log N)$. Its power moments at all phases equal those of the padded vector, including the shift of the original indices.
* [`Rules.count`](Margins/Margin/Progression.lean) and [`eq40`](Margins/Margin/Count.lean) take two predicates on one block. An outer pass entails divisibility by $L$. A pass at $n$ forces an inner pass at $n+2b$ within the block if $b>0$, $W\mid b$ and $b\ge T$. Here $L,W$ are positive, $L\mid W$ and $T\ge0$. The number of disagreements is bounded by the smaller of $2(W+T)/L$ and $2X/L$.
* [`finite_quarter`](Margins/Margin/Exponent.lean) uses $a=\sqrt x$ clipped to $[1/8,7/8]$. With $x,v\ge0$, real $u$, $L\ge X^{x-u}$, $W\le X^{x/a+v}$ and $T\le X^{a+v}$, it gives at most $4X^{1/4+u+v}$ disagreements for that one request.

The divisibility and transfer rules enter the count as hypotheses. The analytic endpoint estimate, strict separation principle, construction of the arithmetic classes, estimates on the periods and uniform passage across orders remain in the written proof.

## Residue corrections, §20

In namespace `Residues` the averaging operators on finitely supported sequences on $\mathbb Z$ translate by multiples of $J$. The [schedule](Variation/Residues/Plan.lean) includes each removed prime and each product of two distinct removed primes. Each prime is coprime to $J$. The primes to correct form a subset of the removed primes. Each correction table has mean zero on its own residue classes.

* [`eq18`](Variation/Residues/Formula.lean) is the declaration for the finite arithmetic of **(53)**. For $S\ne0$, let $Y$ be the result of that formula before restriction to the grid. The theorem includes uniform single and joint residue sums of each averaged input. It preserves sums of $v$ on every residue class modulo every positive divisor of $J$. At a removed prime $q$, the sum of $Y$ on class $i$ multiplied by $qS$ equals $S\sum_j v_j$ plus $(\sum_j l_j)g_q(i)$ if $q$ is corrected. The added term is zero otherwise.
* [`kept_phase`](Variation/Residues/Characters.lean) preserves evaluations when the order divides $J$. At a nontrivial $q$th root and a positive normalization length $N$, [`removed_real`](Variation/Residues/Readout.lean) retains the factor $(\sum_j l_j/N)/S$ in the corrected evaluation. [`restored`](Variation/Residues/Readout.lean) drops this factor only under the exact equality $\sum_j l_j/N=S>0$. The paper instead estimates its error.
* [`radius`](Variation/Residues/Bounds.lean) gives $|Y_j|\le1-\rho/2$ at every integer site. It uses positive moduli, $S>0$, $l_j\ge0$, $|v_j|+l_j\le1$, $|v_j|\le1-\rho$ and a total budget of at most $S/2$ on the table suprema.
* [`bare_bias` and `with_pair`](Variation/Residues/Example.lean) show why uniform marginals alone are insufficient. Take $J=S=1$, $v=0$, a unit mass $l$ at zero and the table $(1/2,-1/2,0)$ at three. The sum in class three modulo five is $1/10$ with averages at 3 and 5 alone. Adding the average at 15 gives zero.

The construction of the inputs, the changes at the ends of the grid, displacement of the polynomial factors, smoothing, the missing-prime argument and the exponent $1/8$ use the written proof.

## Rebuild with an installed toolchain

The two verifiers run offline. They use Python 3.11 or newer, [Lean 4.19.0](https://github.com/leanprover/lean4/releases/tag/v4.19.0) with commit prefix `6caaee842e94` on `PATH` and a built checkout of [Mathlib at c44e0c8](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b). Use the exact revision `c44e0c8ee63ca166450922a373c7409c5d26b00b`, its unchanged `lake-manifest.json` with LF line endings and all eight dependencies at the revisions in [pins.json](Margins/pins.json). Compiler and library files are external inputs.

Use Mathlib's ordinary compiled cache or, from the pinned Mathlib checkout with its package sources in place, build the needed imports. This preparation is separate from verifying the paper.

```sh
lake build Mathlib.Algebra.BigOperators.Finsupp.Basic Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Algebra.Field.Basic Mathlib.Algebra.GeomSum Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Analysis.SpecialFunctions.Log.Basic Mathlib.Analysis.SpecialFunctions.Pow.Real Mathlib.Data.Complex.BigOperators Mathlib.Data.Complex.Norm Mathlib.Data.Int.ModEq Mathlib.Data.Nat.ModEq Mathlib.Data.Nat.Prime.Basic Mathlib.Data.Real.Basic Mathlib.Data.Real.Sqrt Mathlib.Tactic.FieldSimp Mathlib.Tactic.GCongr Mathlib.Tactic.Linarith Mathlib.Tactic.NormNum Mathlib.Tactic.Positivity Mathlib.Tactic.Ring
```

In this `lean` directory, replace `MATHLIB` by the Mathlib source root and `SCRATCH` by an existing writable directory. Use short paths on Windows. The commands compile the proof sources into fresh temporary directories. The default package root is `MATHLIB/.lake/packages`. Use `--packages` if that directory is elsewhere. The scripts look for `.lake/build/lib/lean` under Mathlib and each package.

```sh
python -I -B -X utf8 Margins/verify.py --mathlib "MATHLIB" --scratch "SCRATCH"
python -I -B -X utf8 Variation/verify.py --mathlib "MATHLIB" --scratch "SCRATCH"
```

The Python driver checks each source inventory, the toolchain identifier, the package manifest and the exact names printed by `#print axioms`. It builds with `--trust=0` and warnings as errors. Each `Replay.lean` checks selected dependency lists, traverses the proof's logical dependencies and checks them in an empty Lean kernel environment. Only `propext`, `Classical.choice` and `Quot.sound` are allowed as axioms, with types checked against `Init`. Nonlogical compiler entries are excluded as roots. Unsafe or partial declarations in the proof closure are rejected. The verifier then compares resulting types and rechecks the input files.

The recorded runs used CPython 3.11.9 and 64-bit Windows. The commands above use the installed compiler and Mathlib objects. They do not authenticate the installed binaries, fetch archives or rebuild all of Mathlib. The optional `--archives` argument concerns specific archive byte hashes in the pins and is unnecessary for this route. Reproduction relies on a working Lean kernel, compiler and supporting tools and on the stated correspondence between mathematics and Lean. The transcripts provide evidence for comparison. Only running the two commands rechecks the proofs.
