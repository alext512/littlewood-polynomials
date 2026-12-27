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

abbrev AuditM := StateT (List String) IO

def boundary (env : Environment) (key : Name) (needed denied : List Name) : AuditM Unit := do
  let proof ← collectProof env [key]
  for n in needed do
    unless proof.contains n do modify (s!"Missing {n} in {key}" :: ·)
  for n in denied do
    if proof.contains n then modify (s!"Unexpected {n} in {key}" :: ·)
  let deps := allowed.filter (fun n => proof.contains n)
  IO.println s!"Checked {key} with {proof.size} dependencies including {deps}."
  IO.println s!"  Required {needed}"
  IO.println s!"  Excluded {denied}"

def inspectBoundaries (env : Environment) : AuditM Unit := do
  boundary env `F167.firstD_spec
    [`F167.fits_some, `F167.square_le, `F167.code_size, `F167.firstD, `F167.Fits]
    []
  boundary env `F167.Guard.short
    [`F167.guarded_collision, `F167.code_range, `F167.layers_coprime, `F167.layers_expand,
     `Arithmetic.binary_bound, `Arithmetic.cyclo_dvd_iff, `Arithmetic.cyclo_prod_dvd,
     `Arithmetic.trim]
    [`Arithmetic.collision_room, `Arithmetic.find_tiny]
  boundary env `F167.Guard.extension
    [`F167.Guard.short, `F167.Guard.stride_energy, `F167.short_tail, `F167.stride_sum,
     `F167.uniform, `F167.layers_reverse, `F167.rev_other, `Symmetry.stride_sq,
     `Arithmetic.Tiny.integral, `Arithmetic.Tiny.prolong, `Arithmetic.Tiny.limited,
     `Arithmetic.Limited.chain]
    [`Arithmetic.Tiny.uniform]
  boundary env `F167.Guard.no_peak
    [`F167.geometric, `F167.side_peak, `F167.peak_row, `F167.factor_bound, `F167.weight_identity,
     `F167.Guard.rate_log, `F167.rate_step, `F167.Guard.absorbed, `Arithmetic.Chain.lower,
     `Arithmetic.Chain.diff_bound, `Arithmetic.Chain.testDiff_eq, `Arithmetic.side_product,
     `Arithmetic.self_upper, `Arithmetic.log_cross, `Arithmetic.edge_five]
    [`WeakPNT]
  boundary env `F167.Guard.closes
    [`F167.Guard.extension, `F167.Guard.rigid, `F167.peak_exists, `F167.Guard.no_peak,
     `F167.Guard.low, `Arithmetic.layers_dvd, `Arithmetic.drive_kill, `Arithmetic.real_kill]
    []
  boundary env `F167.Guard.count_neither
    [`F167.Guard.plain_mass, `F167.Guard.budget, `F167.Guard.closes, `F167.two_reflections,
     `F167.prefix_inj, `F167.prefix_mass, `F167.Guard.mass_cost, `Arithmetic.Fourier.count_bound,
     `Arithmetic.Fourier.mode_plain, `Arithmetic.Fourier.Hit.dvd,
     `Arithmetic.Fourier.plain_columns, `Arithmetic.Fourier.hit_probability,
     `Biased.finite_fourier]
    [`Arithmetic.Fourier.count_asymmetric, `Arithmetic.Fourier.exact_count]
  boundary env `F167.Guard.count_fixed
    [`F167.Guard.fixed_mass, `F167.Guard.closes, `F167.Guard.fold_cost, `F167.mode_fixed,
     `F167.fold_recurs, `F167.signed_reverse, `Arithmetic.Fourier.Hit.fold_dvd,
     `Arithmetic.Fourier.fold_match, `Arithmetic.Fourier.paired_inj,
     `Arithmetic.Fourier.paired_reflects, `Arithmetic.Fourier.count_all,
     `Arithmetic.Fourier.hit_probability, `Biased.finite_fourier]
    [`Arithmetic.Fourier.mode_folded, `Arithmetic.Fourier.exact_count]
  boundary env `F167.finite_reconstruction
    [`F167.firstD_spec, `F167.first_guard, `F167.agrees_iff, `F167.Guard.count_unrestricted,
     `F167.Guard.count_neither, `F167.Guard.count_fixed, `F167.Guard.extension,
     `F167.Guard.no_peak, `F167.Guard.closes]
    [`WeakPNT, `Arithmetic.Fourier.exact_count, `Arithmetic.Fourier.count_asymmetric,
     `Arithmetic.Fourier.mode_folded, `Arithmetic.Tiny.uniform, `Arithmetic.find_tiny]
  boundary env `F167.polynomial_reconstruction
    [`F167.finite_reconstruction, `F167.many_image, `F167.injective_words, `F167.on_sites,
     `F167.word_reflects, `F167.member_iff, `F167.Guard.count_fixed, `F167.Guard.count_neither,
     `Arithmetic.signs_eq, `Arithmetic.signs_signs]
    [`WeakPNT, `Arithmetic.Fourier.exact_count]

  boundary env `XII.factor_product
    [`XII.row_scalar, `XII.factor_scalar, `XII.smaller_scalar, `XII.chain_scalar,
     `XII.scalar_expand, `Arithmetic.scalar_ratio, `Arithmetic.coprime_incomparable]
    [`WeakPNT]
  boundary env `XII.finite_inner
    [`XII.Guards.prepare, `XII.Guards.prepare_fixed, `XII.Prepared.reconstruct,
     `F167.polynomial_reconstruction, `F167.Guard.count_neither, `F167.Guard.count_fixed]
    [`WeakPNT, `Arithmetic.Fourier.exact_count]
  boundary env `XII.uniform_guards
    [`XII.uniform_window, `XII.Mild.margin_bound, `XII.Mild.amp_log, `XII.Range.D_le,
     `XII.Range.total_pp, `XII.Range.total_mix, `XII.Range.log_gain]
    []
  boundary env `XII.theorem_one
    [`XII.partA, `XII.Compute.margin_eq, `XII.Compute.check_iff, `XII.bounded_test,
     `XII.coset_binary, `XII.Guards.space, `XII.outer, `XII.finite_inner, `XII.uniform_guards,
     `XII.possible_orders, `XII.screen_window, `XII.Littlewood.forced]
    []
  boundary env `XII.Binary.check_remainder
    [`XII.Binary.run, `XII.Binary.test_iff, `XII.Binary.pivot_iff, `XII.Binary.accept_iff,
     `XII.Binary.eliminate_iff, `XII.Binary.reduce_four, `XII.coset_binary,
     `XII.recover_fixed, `XII.bounded_test]
    [`WeakPNT]
  boundary env `XII.Binary.verify_iff
    [`XII.Binary.check_remainder, `XII.Binary.verify_spec, `XII.Binary.origin_spec,
     `XII.Binary.power_spec, `XII.Binary.join_spec, `XII.Binary.multiply_spec,
     `XII.Binary.extend_spec, `XII.coord_step, `XII.product_column]
    [`WeakPNT]
  boundary env `XII.Binary.implementation
    [`XII.Binary.digits_iff, `XII.Binary.verify_iff, `XII.Binary.blocks_congr,
     `XII.Binary.lossless, `XII.Binary.record_injective, `XII.Binary.Entry.width,
     `XII.Binary.tape_count, `XII.Binary.bit_bound, `XII.Binary.join_fits,
     `XII.Guards.product_width, `XII.Guards.arithmetic_width, `XII.Guards.coord_step_width]
    [`WeakPNT]
  boundary env `XII.strict_costs
    [`XII.uniform_window, `XII.Range.forced_remainder, `XII.Range.maximal,
     `XII.Mild.strict_identity, `XII.Range.total_rough, `XII.Range.total_mix]
    []
  boundary env `XII.Changed.forbidden
    [`XII.Changed.factorization, `XII.odd_quotient, `XII.FullData.preserves,
     `XII.Tuned.incompatible, `XII.Pair.distance, `XII.Pair.bracket, `XII.Spectral.pair,
     `XII.selected_unique, `XII.Edge.support]
    [`WeakPNT]
  boundary env `XII.Frame.Face.lift
    [`XII.Frame.Face.plan, `XII.Frame.Plan.lift, `XII.Frame.Plan.solve,
     `XII.Frame.whole_iff, `XII.Frame.quadrature, `XII.Frame.Active.avoids,
     `XII.Frame.jet_coord, `XII.Frame.mask_error, `XII.Frame.Bounded.gram_error]
    [`WeakPNT]
  boundary env `XII.theorem_two
    [`XII.Family.examples, `XII.Tuned.examples, `XII.Family.largest,
     `XII.Tuned.prepare, `XII.Balanced.seed_even, `XII.FullData.change,
     `XII.move_at, `XII.unit_product, `XII.Changed.forbidden, `XII.Frame.Face.lift,
     `XII.Frame.prices, `XII.Frame.uniform_space, `XII.Family.jet_control,
     `XII.Family.every_polynomial, `XII.finite_inner, `XII.uniform_window,
     `XII.Family.enough, `XII.Mild.margin_bound,
     `XII.Deletion.last_quotient, `XII.Balanced.delete_quotient]
    []

def privateModule (m : Name) : Bool :=
  [`XII, `F167, `Audit, `Arithmetic, `Biased, `Symmetry, `Obstruction, `PrimeNumberTheoremAnd].any
    (fun base => base.isPrefixOf m)

def kindOf : ConstantInfo → String
  | .defnInfo _ => "def"
  | .thmInfo _ => "theorem"
  | .axiomInfo _ => "axiom"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quotient"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

/-- Export one bounded batch. Keep this loop separate from the outer one
to bound the Lean interpreter stack even on very large dependency graphs. -/
@[noinline] def writeRows (src : Environment) (ids : Std.HashMap Name Nat)
    (f : IO.FS.Handle) (rows : List (Name × ConstantInfo)) : IO Unit := do
  for (n, ci) in rows do
    let some i := src.getModuleIdxFor? n | throw (IO.userError s!"No source for {n}")
    let extra := match ci with
      | .inductInfo value => value.all ++ value.ctors
      | .ctorInfo value => [value.induct]
      | _ => []
    let mut refs := ""
    for dep in extra ++ ci.getUsedConstantsAsSet.toList do
      let some j := ids[dep]? | throw (IO.userError s!"Untracked dependency {dep} of {n}")
      refs := refs ++ " " ++ toString j
    let name := Json.compress (toJson n.toString)
    let owner := src.header.moduleNames[i]!
    f.putStrLn s!"{ids[n]!}\t{name}\t{owner}\t{kindOf ci}\t{refs.trim}"

/-- Export the checked closure for an independent per-declaration dependency
calculation. This also records the extra edges for inductive families. -/
def writeTrace (src : Environment) (cs : Batch) (path : String) : IO Unit := do
  let rows := cs.toList
  let mut ids : Std.HashMap Name Nat := {}
  for (n, _) in rows do ids := ids.insert n ids.size
  IO.FS.withFile path .write fun f => do
    f.putStrLn "id\tname\tmodule\tkind\tdependencies"
    let mut pending := rows
    while !pending.isEmpty do
      writeRows src ids f (pending.take 256)
      pending := pending.drop 256
  IO.println s!"Wrote the {cs.size}-node kernel dependency graph to {path}."

def replayAll (src : Environment) (roots : List Name) (graph : String) : IO Unit := do
  let cs ← collectProof src roots
  let init ← importModules #[{module := `Init}] {}
  for n in allowed do
    let some expected := init.find? n | throw (IO.userError s!"Missing standard axiom {n}")
    let some used := cs[n]? | throw (IO.userError s!"Standard dependency not found {n}")
    unless (used matches .axiomInfo _) && expected.type == used.type &&
        expected.levelParams == used.levelParams do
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
    unless checked.value? true == ci.value? true && kindOf checked == kindOf ci do
      throw (IO.userError s!"Changed declaration body or kind after replay {n}")
  IO.println s!"Kernel accepted {total} entries in {batches} batches. Verified {cs.size} types, bodies and kinds."
  writeTrace src cs graph

/-- Resolve all indexed keys in the actual import graph and check each source location. -/
def checkIndex (src : Environment) (path : String) : IO Unit := do
  let lines := (← IO.FS.readFile path).splitOn "\n"
  let mut seen : Std.HashSet Name := {}
  let mut refs := 0
  for line in lines.drop 1 do
    if line.isEmpty then continue
    let [decl, owner, kind, _, cites] := line.splitOn "\t" |
      throw (IO.userError s!"Malformed source index row {line}")
    let n := decl.toName
    if seen.contains n then throw (IO.userError s!"Repeated indexed name {n}")
    seen := seen.insert n
    if cites != "-" then refs := refs + 1
    let some ci := src.find? n | throw (IO.userError s!"Missing indexed name {n}")
    if ci.isUnsafe || ci.isPartial then throw (IO.userError s!"Unchecked indexed name {n}")
    let some i := src.getModuleIdxFor? n | throw (IO.userError s!"No module for indexed {n}")
    let actual := src.header.moduleNames[i]!
    unless actual == owner.toName do
      throw (IO.userError s!"Wrong module for {n} expected {owner}, found {actual}")
    unless kind == kindOf ci do throw (IO.userError s!"Indexed kind mismatch for {n}")
  if seen.isEmpty || refs == 0 then throw (IO.userError "Empty source index")
  IO.println s!"Checked {seen.size} indexed declarations, {refs} with stated roles."

def main (args : List String) : IO Unit := do
  let [mode, manifest, index, graph] := args | throw (IO.userError "Expected mode, module list, source index and graph path")
  unless mode = "replay" || mode = "inspect" || mode = "locate" do
    throw (IO.userError "Unknown mode")
  let expected := ((← IO.FS.readFile manifest).splitOn "\n").filter (!·.isEmpty)
  let mut modules := []
  initSearchPath (← findSysroot)
  let src ← importModules #[{module := `Audit}] {}
  let mut roots := []
  let mut rootNames : Std.HashSet Name := {}
  let mut privateCount := 0
  let mut pmods := 0
  let mut ignored := 0
  for m in src.header.moduleNames, data in src.header.moduleData do
    unless privateModule m do continue
    modules := m.toString :: modules
    let mut count := 0
    for ci in data.constants do
      if ci.isUnsafe || ci.isPartial then
        if let .thmInfo _ := ci then throw (IO.userError s!"Unsafe theorem {ci.name}")
        ignored := ignored + 1
        continue
      if let .axiomInfo _ := ci then throw (IO.userError s!"Project axiom {ci.name}")
      -- Modules can generate a second copy of the same equation theorem.
      -- Every occurrence must have exactly the type and body being replayed.
      let some actual := src.find? ci.name | throw (IO.userError s!"Missing root {ci.name}")
      unless ci.type == actual.type && ci.levelParams == actual.levelParams &&
          ci.value? true == actual.value? true && kindOf ci == kindOf actual do
        throw (IO.userError s!"Different root declaration {ci.name} in {m}")
      if rootNames.contains ci.name then
        IO.println s!"Matched duplicate root {ci.name} in {m}."
      rootNames := rootNames.insert ci.name
      if let .thmInfo _ := ci then count := count + 1
      roots := ci.name :: roots
    pmods := pmods + 1
    privateCount := privateCount + count
  if privateCount == 0 then throw (IO.userError "No project theorems")
  IO.println s!"Project proof includes {privateCount} theorem declarations in {pmods} modules."
  IO.println s!"Ignored {ignored} nonlogical compiler entries. All logical roots {roots.length}."
  IO.println s!"Matched {roots.length} root occurrences to {rootNames.size} distinct names."
  unless expected.mergeSort = modules.mergeSort do
    let extra := modules.filter (!expected.contains ·)
    let missing := expected.filter (!modules.contains ·)
    throw (IO.userError s!"Module inventory mismatch: extra {extra}, missing {missing}")
  IO.println s!"Imported project and support modules match the source inventory."
  checkIndex src index
  if mode = "locate" then
    IO.println "Index only. No proof boundary check or kernel replay requested."
    return
  let (_,problems) ← (inspectBoundaries src).run []
  unless problems.isEmpty do
    for p in problems.reverse do IO.println p
    throw (IO.userError "A proof boundary failed")
  IO.println "All proof boundaries agree."
  if mode = "replay" then replayAll src roots graph
  else IO.println "Inspection only. No kernel replay requested."
