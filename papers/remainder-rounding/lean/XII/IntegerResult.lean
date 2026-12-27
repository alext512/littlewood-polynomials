import XII.TraceWidth

/-! Part A §5 as an exact bounded-digit test with a polynomial bit count for integer data, tables and arithmetic. -/
namespace XII.Binary
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
section

variable {n k : ℕ} {a : Bool} {R : ℤ[X]} {c : ℝ}

abbrev Workspace (n k : ℕ) (a : Bool) (R : ℤ[X]) :=
  (Slot (modulus n k).natDegree (Nat.clog 2 (n+1)) → {z : ℤ // Entry n k a R z}) ×
  (Fin ((modulus n k).natDegree+1) → Rows (modulus n k).natDegree)

abbrev Storage (n k : ℕ) :=
  Tape (modulus n k).natDegree (Nat.clog 2 (n+1)) (magnitude n k)

theorem lossless (h : Guards n k) (hr : Size (digitBound n k) R) (a : Bool) :
    ∃ f : Workspace n k a R → Storage n k, Function.Injective f := by
  let packState : Workspace n k a R → State n k (modulus n k).natDegree (Nat.clog 2 (n+1)) :=
    fun u => (fun i => ⟨(u.1 i).val,Entry.width h hr (u.1 i).property⟩,u.2)
  refine ⟨record ∘ packState,(record_injective _ _ _ _).comp ?_⟩
  intro u v he
  have hb := congrArg Prod.snd he
  refine Prod.ext (funext fun i => Subtype.ext ?_) hb
  have ha := congrArg Subtype.val (congrFun (congrArg Prod.fst he) i)
  exact ha

/-- The arithmetic decision, uniform size control for every trial, and an
injective encoding of the tables and the full binary elimination history. -/
theorem implementation (h : Guards n k) (hc : c ≤ 1) (a : Bool) :
    let d := (modulus n k).natDegree
    let B := digitBound n k
    let f := pack d B (modulus n k).coeff h.size_F_digit
    let b : ℝ := 2048*(16*(k:ℝ)^2)*Real.log n
    k ≤ d ∧ d ≤ 16*k^2 ∧
    (Test n k a c ↔ ∃ u : Digits d B,
      verifyDigits n k a f u = true ∧ RealImage n k c (asPoly u)) ∧
    (∀ u : Digits d B, ∃ E : Workspace n k a (asPoly u) → Storage n k,
      Function.Injective E) ∧
    Fintype.card (Storage n k) = 2^storedBits n k ∧
    (storedBits n k : ℝ) ≤
      128*(16*(k:ℝ)^2+1)^2 * (b+1) * (5*b+9) + (16*(k:ℝ)^2+1)^3 := by
  refine ⟨degree_lower h.toRange,h.degree,digits_iff h hc,fun u => lossless h ?_ a,
    tape_bits n k,bit_bound h⟩
  have hd := (Nat.zero_le _).trans_lt (h.reduced 0)
  rw [Size,asPoly_coeff hd]
  exact unpack_size u

end
end XII.Binary
