import LocalXII.ScaleQ
import Arithmetic.Binomial

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Cost
open SignReserve Schedule Compression
open scoped Classical
variable {n d s j D u v q b : ℕ} {m g : ℕ → ℕ} {mode : Option ℤ}
  {L P G T : ℤ[X]} {A B W : ℝ[X]} {x y : ℝ}

/-- Heights are exponents, excluding sign and the top magnitude bit. -/
def Height (b : ℕ) (Q : ℝ[X]) := ∀ i, |Q.coeff i| ≤ 2^b
def Bits (b : ℕ) (Q : ℤ[X]) := Height b (Q.map toReal)

theorem bits_iff : Bits b P ↔ ∀ i, |P.coeff i| ≤ (2:ℤ)^b := by
  simp only [Bits,Height,coeff_map,toReal,Int.coe_castRingHom]
  exact ⟨fun h i => by exact_mod_cast h i,fun h i => by exact_mod_cast h i⟩

theorem cheaper (le : u ≤ v) : (2:ℝ)^u ≤ 2^v :=
  pow_le_pow_right₀ (by norm_num) le

theorem Height.mono (a : Height u A) (le : u ≤ v) : Height v A :=
  fun i => (a i).trans (cheaper le)

theorem Bits.mono (a : Bits u P) (le : u ≤ v) : Bits v P :=
  Height.mono a le

theorem hzero (b : ℕ) : Height b 0 :=
  fun i => by rw [coeff_zero,abs_zero]; positivity

theorem cost_add (a : |x| ≤ 2^b) (c : |y| ≤ 2^b) : |x+y| ≤ 2^(b+1) :=
  (abs_add_le _ _).trans ((add_le_add a c).trans_eq (by rw [pow_succ,mul_two]))

theorem Height.add (a : Height b A) (c : Height b B) : Height (b+1) (A+B) :=
  fun i => by rw [coeff_add]; exact cost_add (a i) (c i)

theorem Height.sub (a : Height b A) (c : Height b B) : Height (b+1) (A-B) :=
  fun i => by
    rw [coeff_sub,sub_eq_add_neg]
    exact cost_add (a i) (by rw [abs_neg]; exact c i)

theorem Height.lin (a : Height b A) (h : |x| ≤ 1) : Height b (C x * A) := by
  intro i
  rw [coeff_C_mul,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) h).trans (a i)

theorem Height.mix (a : Height b A) (n : ℕ) (val : ∀ σ, mode = some σ → Bit σ) :
    Height (b+1) (LocalXII.mix n A mode) := by
  cases mode with
  | none => exact a.mono (Nat.le_succ _)
  | some σ =>
    have e : Height b (reflect (n-1) A) :=
      fun i => by rw [coeff_reflect]; exact a _
    exact a.add (e.lin (by rcases val σ rfl with rfl|rfl <;> norm_num))

end Cost

end
end LocalXII
