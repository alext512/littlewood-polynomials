import Arithmetic.IntegralExtension

/-! Padding a representation only appends zero coefficients. In particular
the polynomial and its degree are independent of this operation. -/
namespace Arithmetic.Harmonic
open Finset Polynomial
open scoped Classical
noncomputable section

variable {D : ℕ} {f p : ℕ → ℕ} {g : ℕ → ℤ} {c : Coeffs D f} {v : ℕ → ℂ}

def padded (p : ℕ → ℕ) (c : Coeffs D f) : Coeffs D p :=
  fun t i => if h : i.val < f t.1 then c t ⟨i.val,h⟩ else 0

theorem padded_sum (c : Coeffs D f) (t : Root D) (h : f t.1 ≤ p t.1) (F : ℕ → ℂ) :
    ∑ i : Fin (f t.1), c t i * F i =
      ∑ i : Fin (p t.1), padded p c t i * F i := by
  apply Fintype.sum_of_injective (Fin.castLE h) (Fin.castLE_injective h)
  · intro j hj
    have hh : ¬ j.val < f t.1 := fun e => hj ⟨⟨j.val,e⟩,rfl⟩
    rw [padded,dif_neg hh,zero_mul]
  · intro i
    simp [padded]

theorem Expanded.pad (hc : Expanded v c) (h : ∀ i ∈ Icc 1 D, f i ≤ p i) :
    Expanded v (padded p c) := by
  intro P
  rw [hc]
  exact sum_congr rfl fun t _ => padded_sum c t (h _ t.1.property) (pair P (rate t))

theorem padded_component (c : Coeffs D f) (t : Root D) (h : f t.1 ≤ p t.1) :
    component (padded p c) t = component c t := by
  unfold component
  symm
  apply Fintype.sum_of_injective (Fin.castLE h) (Fin.castLE_injective h)
  · intro j hj
    have hh : ¬ j.val < f t.1 := fun e => hj ⟨⟨j.val,e⟩,rfl⟩
    rw [padded,dif_neg hh,_root_.map_zero,zero_mul]
  · intro i
    simp [padded]

theorem empty_component (c : Coeffs D f) (t : Root D) (h : f t.1 = 0) :
    component c t = 0 := by
  apply sum_eq_zero
  intro i _
  exact False.elim (Nat.not_lt_zero i.val (i.isLt.trans_le h.le))

def multiplicities (g : ℕ → ℤ) := raised (minimal (intSeq g)) (fun _ => 0)

def levels (g : ℕ → ℤ) (p : ℕ → ℕ) := fun d => max (p d) (multiplicities g d)

theorem padded_levels (g : ℕ → ℤ) (p : ℕ → ℕ) :
    levels g p = raised (minimal (intSeq g)) p := by
  funext d
  simp [levels,multiplicities,raised]

theorem levels_chain (h : Limited (minimal (intSeq g)) D)
    (hp : ∀ i ∈ Icc 1 D, p i ≤ D) : Chain D p (levels g p) g := by
  rw [padded_levels]
  exact h.chain hp

theorem expanded_exact (h : Limited (minimal (intSeq g)) D) :
    ∃ c : Coeffs D (multiplicities g), Expanded (intSeq g) c ∧
      ∀ t : Root D, (multiplicities g t.1 = 0 → component c t = 0) ∧
        (0 < multiplicities g t.1 → (component c t).degree = ↑(multiplicities g t.1-1)) := by
  have hc : Chain D (fun _ => 0) (multiplicities g) g := h.chain fun _ _ => Nat.zero_le _
  obtain ⟨c,he⟩ := decompose hc.kill
  exact ⟨c,he,fun t => ⟨empty_component c t,he.active hc⟩⟩

end
end Arithmetic.Harmonic
