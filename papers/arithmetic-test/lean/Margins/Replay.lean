import Lean
import Lean.Replay

/-!
Run independently of the proof modules. Inspect the complete logical
declaration set, check the exact dependencies of selected proofs, then
replay their closure from an empty kernel environment. The compiler's
unsafe auxiliary entries are excluded and forbidden as dependencies.
-/
open Lean

abbrev Batch := Std.HashMap Name ConstantInfo

def allowed : List Name := [`propext,`Quot.sound,`Classical.choice]

def collectProof (env : Environment) (seeds : List Name) : IO Batch := do
  let mut todo := seeds
  let mut checked : Batch := {}
  while !todo.isEmpty do
    let decl := todo.head!
    todo := todo.tail!
    if checked.contains decl then continue
    let some ci := env.find? decl | throw (IO.userError s!"Missing {decl}")
    if ci.isUnsafe || ci.isPartial then throw (IO.userError s!"Unchecked {decl}")
    if let .axiomInfo _ := ci then
      unless allowed.contains decl do throw (IO.userError s!"Unexpected axiom {decl}")
    checked := checked.insert decl ci
    for dep in ci.getUsedConstantsAsSet do
      todo := dep :: todo
    if let .inductInfo val := ci then
      todo := val.all ++ val.ctors ++ todo
    if let .ctorInfo val := ci then
      todo := val.induct :: todo
  return checked

def boundary (env : Environment) (key : Name) (needed denied : List Name) : IO Unit := do
  let proof ← collectProof env [key]
  for n in needed do
    unless proof.contains n do throw (IO.userError s!"Missing {n} in {key}")
  for n in denied do
    if proof.contains n then throw (IO.userError s!"Unexpected {n} in {key}")
  let deps := allowed.filter (fun n => proof.contains n)
  IO.println s!"Checked {key} with {proof.size} dependencies including {deps}."
  IO.println s!"  Required {needed}"
  IO.println s!"  Excluded {denied}"

def inspectBoundaries (env : Environment) : IO Unit := do
  boundary env `Margin.Lower.padded
    [`Margin.Lower.translated, `Margin.Lower.original_nodes, `Margin.inside_shift, `Margin.reindex, `Margin.restrict_sum]
    [`Margin.Endpoint, `Margin.Represents]
  boundary env `Margin.replace_all
    [`Margin.Lower.replace, `Margin.Column.quotient, `Margin.Lower.tail_zero, `Margin.Lower.padded]
    [`Margin.weighted_upper, `Margin.Endpoint, `Margin.Normalized]
  boundary env `Margin.weighted_identity
    [`Margin.replace_all, `Margin.reciprocal_node]
    [`Margin.Endpoint, `Margin.Normalized]
  boundary env `Margin.left_budget
    [`Margin.left_le_edges, `Margin.split_loss, `Margin.total_loss, `Margin.cost_nonneg, `Margin.pad_bound]
    [`Margin.Endpoint, `Margin.Represents]
  boundary env `Margin.inside_estimate
    [`Margin.pointwise, `Margin.node_inside, `Margin.restrict_sum, `Margin.pad_bound]
    [`Margin.Lower, `Margin.Endpoint]
  boundary env `Margin.weighted_lower
    [`Margin.inside_estimate, `Margin.split_loss, `Margin.split_domain, `Margin.weighted_total]
    [`Margin.Lower, `Margin.Endpoint]
  boundary env `Margin.eq38
    [`Margin.weighted_lower, `Margin.loss_nonneg]
    [`Margin.Endpoint, `Margin.Represents]
  boundary env `Margin.eq39
    [`Margin.eq38, `Margin.weighted_upper, `Margin.weighted_identity, `Margin.harmonic_control, `Margin.harmonic_le, `Margin.frozen_le]
    [`Margin.Endpoint, `Margin.Separation]
  boundary env `Margin.linear_margin
    [`Margin.weighted_lower, `Margin.weighted_upper, `Margin.Endpoint.budget, `Margin.left_budget, `Margin.harmonic_le, `Margin.weighted_identity]
    [`Margin.eq38, `Margin.eq39, `Margin.Separation, `Margin.Rules]
  boundary env `Margin.eq37
    [`Margin.linear_margin, `Margin.Endpoint.budget]
    [`Margin.Separation, `Margin.Rules]
  boundary env `Margin.inward
    [`Margin.linear_margin, `Margin.support, `Margin.corner_in, `Margin.corner_value, `Margin.Separation, `Margin.EdgeEstimate, `Margin.Family.moment, `Margin.SameData]
    [`Margin.Rules, `Margin.finite_quarter]
  boundary env `Margin.Rules.count
    [`Margin.Rules.inject, `Margin.Rules.forbid, `Margin.Rules.recover, `Margin.Rules.mod_mul, `Margin.jump_bounds]
    [`Margin.Endpoint, `Margin.rate_quarter]
  boundary env `Margin.eq40
    [`Margin.Rules.period_bound, `Margin.Rules.divisor_bound, `Margin.Rules.count]
    [`Margin.Separation, `Margin.linear_margin]
  boundary env `Margin.rate_minimum
    [`Margin.clip_minimizes, `Margin.low_top, `Margin.middle_top, `Margin.high_top]
    [`Margin.Rules]
  boundary env `Margin.rate_quarter
    [`Margin.middle_top, `Margin.low_top]
    [`Margin.eq40]
  boundary env `Margin.finite_quarter
    [`Margin.rate_bound, `Margin.remove_divisor, `Margin.rate_quarter, `Margin.Rules.period_bound, `Margin.Rules.divisor_bound]
    [`Margin.Endpoint, `Margin.Separation, `Margin.linear_margin]
  boundary env `Margin.Readback.realize
    [`Margin.Readback.Closed, `Margin.Readback.rebase, `Margin.Readback.powers, `Margin.Readback.reflected]
    [`Margin.Endpoint, `Margin.Separation, `Margin.EdgeEstimate]
  boundary env `Margin.Readback.normalize
    [`Margin.Readback.read, `Margin.Readback.realize, `Margin.Readback.Raw, `Margin.Separation]
    [`Margin.Endpoint, `Margin.EdgeEstimate, `Margin.linear_margin]
  boundary env `Margin.Readback.contracted
    [`Margin.Readback.normalize, `Margin.inward, `Margin.linear_margin, `Margin.reindex, `Margin.inside_shift]
    [`Margin.Rules, `Margin.rate_bound]

def projectModule (m : Name) : Bool := (`Margin).isPrefixOf m

def replayAll (src : Environment) (roots : List Name) : IO Unit := do
  let cs ← collectProof src roots
  let init ← importModules #[{module := `Init}] {}
  for n in allowed do
    let some expected := init.find? n | throw (IO.userError s!"Missing standard axiom {n}")
    let some used := cs[n]? | throw (IO.userError s!"Standard dependency not found {n}")
    unless expected.type == used.type && expected.levelParams == used.levelParams do
      throw (IO.userError s!"Changed type for {n}")
    IO.println s!"Axiom {n} agrees with the pinned Init."
  IO.println s!"Rechecking {cs.size} declarations including transitive dependencies."
  -- The kernel generates all four quotient primitives together.
  (← IO.getStdout).flush
  let queue := cs.erase `Quot.mk |>.erase `Quot.lift |>.erase `Quot.ind
  let mut parts : Std.HashMap Nat Batch := {}
  for (n, ci) in queue do
    let some i := src.getModuleIdxFor? n | throw (IO.userError s!"No module for {n}")
    parts := parts.insert i ((parts.getD i {}).insert n ci)
  let mut kernel := (← mkEmptyEnvironment 0).toKernelEnv
  let mut total := 0
  let mut batches := 0
  for i in [:src.header.moduleNames.size] do
    let some part := parts[i]? | continue
    let next ← Environment.replay part (Environment.ofKernelEnv kernel)
    kernel := next.toKernelEnv
    batches := batches + 1
    total := total + part.size
    if batches % 250 == 0 then
      IO.println s!"Replayed {total} entries in {batches} batches."
      (← IO.getStdout).flush
  unless total == queue.size do throw (IO.userError "Incomplete replay queue")
  for (n,ci) in cs do
    let some checked := kernel.find? n | throw (IO.userError s!"Missing replay result {n}")
    unless checked.type == ci.type && checked.levelParams == ci.levelParams do
      throw (IO.userError s!"Changed type after replay {n}")
  IO.println s!"Kernel accepted {total} entries in {batches} batches. Verified {cs.size} types."

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let src ← importModules #[{module := `Margin.Audit}] {}
  let mut roots := []
  let mut projectCount := 0
  let mut pmods := 0
  let mut ignored := 0
  for m in src.header.moduleNames, data in src.header.moduleData do
    unless projectModule m do continue
    let mut count := 0
    for ci in data.constants do
      if ci.isUnsafe || ci.isPartial then
        if let .thmInfo _ := ci then throw (IO.userError s!"Unsafe theorem {ci.name}")
        ignored := ignored + 1
        continue
      if let .axiomInfo _ := ci then throw (IO.userError s!"Project axiom {ci.name}")
      if let .thmInfo _ := ci then count := count + 1
      roots := ci.name :: roots
    pmods := pmods + 1
    projectCount := projectCount + count
  if projectCount == 0 then throw (IO.userError "No project theorems")
  IO.println s!"Project proof includes {projectCount} theorem declarations in {pmods} modules."
  IO.println s!"Ignored {ignored} nonlogical compiler entries. All logical roots {roots.length}."
  inspectBoundaries src
  replayAll src roots
