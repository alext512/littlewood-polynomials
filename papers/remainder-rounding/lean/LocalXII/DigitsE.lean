import LocalXII.NormalizeE

namespace LocalXII
open Polynomial Finset Arithmetic
noncomputable section

namespace Spec

variable {u h : ℕ}

def lowCode (u h : ℕ) (f : ℕ → ℕ) := ∑ i ∈ range h, u^i * f i

theorem low_bound (f : ℕ → ℕ) (_p : 0 < u) (small : ∀ i, f i < u) (h : ℕ) :
    lowCode u h f < u^h := by
  induction h with
  | zero => simp [lowCode]
  | succ h ih =>
    rw [lowCode,Finset.sum_range_succ,pow_succ]
    have le := Nat.mul_le_mul_left (u^h) (show f h+1 ≤ u from small h)
    rw [Nat.mul_add,Nat.mul_one] at le
    unfold lowCode at ih
    omega

theorem low_injective (f g : ℕ → ℕ) (p : 0 < u)
    (sf : ∀ i, f i < u) (sg : ∀ i, g i < u)
    (eq : lowCode u h f = lowCode u h g) : ∀ i < h, f i = g i := by
  induction h with
  | zero => simp
  | succ h ih =>
    have e : lowCode u h f + u^h*f h = lowCode u h g + u^h*g h := by
      simpa only [lowCode,Finset.sum_range_succ] using eq
    have top : f h = g h := by
      have hh := congrArg (· / u^h) e
      dsimp only at hh
      rw [Nat.add_mul_div_left _ _ (pow_pos p _),Nat.add_mul_div_left _ _ (pow_pos p _),
        Nat.div_eq_of_lt (low_bound f p sf h),Nat.div_eq_of_lt (low_bound g p sg h),
        zero_add,zero_add] at hh
      exact hh
    rw [top] at e
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|lt
    · exact top
    · exact ih (Nat.add_right_cancel e) i lt

abbrev Arrangement (u : ℕ) := Equiv.Perm (Fin u)

def digitsOf (σ : Arrangement u) (i : ℕ) := if h : i < u then (σ ⟨i,h⟩).val else 0

def code (σ : Arrangement u) := ∑ i : Fin u, u^i.val*(σ i).val

theorem encode (σ : Arrangement u) : code σ = lowCode u u (digitsOf σ) := by
  rw [lowCode,← Fin.sum_univ_eq_sum_range (fun i => u^i * digitsOf σ i)]
  simp [digitsOf,code]

theorem digits_lt (p : 0 < u) (σ : Arrangement u) (j : ℕ) : digitsOf σ j < u := by
  unfold digitsOf
  split
  · exact Fin.isLt _
  · exact p

theorem code_lt (p : 0 < u) (σ : Arrangement u) : code σ < u^u := by
  rw [encode]
  exact low_bound _ p (digits_lt p σ) _

theorem code_inj (p : 0 < u) : Function.Injective (code (u:=u)) := by
  intro σ τ eq
  rw [encode,encode] at eq
  ext i
  have same := low_injective _ _ p (digits_lt p σ) (digits_lt p τ) eq i.val i.isLt
  simpa [digitsOf] using same

end Spec

end
end LocalXII
