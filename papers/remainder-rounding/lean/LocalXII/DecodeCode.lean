import LocalXII.BaseVand
import Mathlib.GroupTheory.Perm.Fin

namespace LocalXII
open Polynomial Finset Arithmetic
noncomputable section

namespace Spec
namespace Decoder
variable {u h i j : ℕ}

/-- Read a base-u digit by two integer divisions. -/
def digit (u j i : ℕ) := j/u^i % u

theorem read_off (p : 0 < u) (f : ℕ → ℕ) (sf : ∀ i, f i < u) (hi : i < h) :
    digit u (lowCode u h f) i = f i := by
  induction h with
  | zero => omega
  | succ h ih =>
    rw [lowCode,Finset.sum_range_succ]
    change digit u (lowCode u h f + u^h*f h) i = _
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|q
    · rw [digit,Nat.add_mul_div_left _ _ (pow_pos p _),
        Nat.div_eq_of_lt (low_bound _ p sf _),zero_add,Nat.mod_eq_of_lt (sf _)]
    obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le (show i + 1 ≤ h from q)
    have pow : u^h = u^i * (u*u^l) := by
      conv_lhs => rw [hl,pow_add,pow_succ,mul_assoc]
    rw [digit,pow,mul_assoc,mul_assoc,Nat.add_mul_div_left _ _ (pow_pos p _),
      Nat.add_mul_mod_self_left]
    exact ih q

def line (u j : ℕ) (i : Fin u) := digit u j i.val

theorem at_code (p : 0 < u) (σ : Arrangement u) (i : Fin u) :
    line u (code σ) i = (σ i).val := by
  rw [line,encode,read_off p _ (digits_lt p σ) i.isLt]
  simp [digitsOf]

/-- Every comparison depends only on the digit positions. -/
def signed (u j : ℕ) : ℤ :=
  ∏ b : Fin u, ∏ a ∈ Iio b, if line u j a < line u j b then (1:ℤ) else -1

theorem signed_code (p : 0 < u) (σ : Arrangement u) :
    signed u (code σ) = Equiv.Perm.sign σ := by
  rw [Equiv.Perm.sign_eq_prod_prod_Iio]
  simp only [signed,at_code p,Units.coe_prod,apply_ite Units.val,Units.val_one,
    Units.val_neg,Fin.lt_def]

end Decoder
end Spec

end
end LocalXII
