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
  boundary env `Interpolation.Plan.lift
    [`Interpolation.Plan.parity, `Interpolation.Plan.red_Q, `Interpolation.Plan.allowance, `Interpolation.Plan.full, `Interpolation.power_two, `Interpolation.split, `Interpolation.layer, `Interpolation.red_eq, `Interpolation.red_surjective]
    [`Interpolation.Plan.correction, `Interpolation.coprime, `Interpolation.Plan.join]
  boundary env `Interpolation.coprime
    [`Interpolation.unit_value, `Interpolation.gcd_factor, `Interpolation.primitive, `Interpolation.domain, `Interpolation.characteristic]
    [`Interpolation.prime_value, `Interpolation.lower, `Interpolation.Plan.lift]
  boundary env `Interpolation.Plan.pays
    [`Interpolation.Plan.local_dvd, `Interpolation.Plan.other_unit, `Interpolation.Plan.even_unit, `Interpolation.Plan.present, `Interpolation.Plan.missing, `Interpolation.prime_value, `Interpolation.lower, `Interpolation.difference, `Interpolation.iterate_power, `Interpolation.ceiling_iff]
    [`Interpolation.Plan.lift, `Interpolation.Plan.join]
  boundary env `Interpolation.Plan.correction
    [`Interpolation.Plan.pays, `Interpolation.periodic, `Interpolation.Plan.prescribed, `Interpolation.odd_power, `Interpolation.two_coprime]
    [`Interpolation.Plan.join, `Interpolation.Plan.lift]
  boundary env `Interpolation.Plan.interpolate
    [`Interpolation.Plan.lift, `Interpolation.Plan.join, `Interpolation.Plan.correction, `Interpolation.by_prime, `Interpolation.coprime, `Interpolation.Plan.pays]
    [`Interpolation.phase, `Interpolation.internal_pair]
  boundary env `Interpolation.Plan.all_roots
    [`Interpolation.at_primitive, `Interpolation.Plan.q_pos]
    [`Interpolation.Plan.join, `Interpolation.Plan.lift]
  boundary env `Interpolation.internal_pair
    [`Interpolation.weighted_pair, `Interpolation.weighted_zero, `Interpolation.shift, `Interpolation.smaller, `Interpolation.apply_pair]
    [`Interpolation.Plan.join, `Interpolation.phase]
  boundary env `Interpolation.phase
    [`Interpolation.integral_pair, `Interpolation.pair_J, `Interpolation.pair_cast, `Interpolation.pair_add]
    [`Interpolation.Plan.interpolate, `Interpolation.internal_pair]
  boundary env `Interpolation.Plan.solve
    [`Interpolation.Plan.interpolate, `Interpolation.Plan.column_value, `Interpolation.Plan.all_roots, `Interpolation.Plan.internal, `Interpolation.Plan.real_zero, `Interpolation.internal_pair, `Interpolation.from_span, `Interpolation.expand_left, `Interpolation.expand_right, `Interpolation.phase]
    []

def projectModule (m : Name) : Bool := (`Interpolation).isPrefixOf m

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
  let src ← importModules #[{module := `Interpolation.Audit}] {}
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
