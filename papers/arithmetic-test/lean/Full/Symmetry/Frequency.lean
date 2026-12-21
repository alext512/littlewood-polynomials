import Symmetry.Powers
import Symmetry.ProfileCount

namespace Symmetry
open Finset

open Polynomial
noncomputable section

/-! The integer power table, the exact finite modulus and a single
choice of integral correction at every site and frequency. -/

variable {n k F : ℕ}

def phase (a : Biased.Mode k F) (i : ℕ) : ℝ :=
  (2/(F:ℝ)) * ∑ t : Fin k, ((a t).val : ℝ) * (i:ℝ)^t.val
def nearest (a : Biased.Mode k F) : Seq ℤ :=
  fun i => -⌊phase a i + 1/2⌋
def remainder (a : Biased.Mode k F) : Seq ℝ :=
  phase a + liftZ (nearest a)
def first (n : ℕ) {R : Type} (u : Seq R) (i : Fin n) : R := u i.val
def rounds (n k F : ℕ) : Biased.Rounding n k F :=
  fun a => first n (nearest a)

theorem power_budget (hn : 2 ≤ n) (k : ℕ) :
    Biased.budget (Orbit.powers n k) (n^(k+1)) := by
  intro t
  calc
    _ ≤ ∑ _ : Fin n, ((n:ℤ)^t.val) := by
      apply sum_le_sum
      intro i _
      unfold Orbit.powers
      rw [abs_of_nonneg (by positivity)]
      exact_mod_cast Nat.pow_le_pow_left i.isLt.le t.val
    _ = (n:ℤ)^(t.val+1) := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,pow_succ']
    _ < _ := by
      exact_mod_cast Nat.pow_lt_pow_right (by omega : 1 < n) (Nat.succ_lt_succ t.isLt)

theorem modulus_two (hn : 2 ≤ n) (k : ℕ) : 2 ≤ n^(k+1) := by
  apply hn.trans
  simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < n) (by omega : 1 ≤ k+1)

theorem phase_plain (a : Biased.Mode k F) :
    Plain k (remainder a - liftZ (nearest a)) := by
  rw [remainder,add_sub_cancel_right]
  exact powers_plain univ _ (fun t : Fin k => ((a t).val:ℝ)) Fin.val fun i _ => i.isLt

theorem nearest_bound (a : Biased.Mode k F) (i : ℕ) : |remainder a i| ≤ 1/2 := by
  have p := Int.floor_le (phase a i + 1/2)
  have q := Int.lt_floor_add_one (phase a i + 1/2)
  simp only [remainder,Pi.add_apply,nearest,liftZ,Int.cast_neg]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem residual_eq (a : Biased.Mode k F) (n : ℕ) :
    Biased.residual (Orbit.powers n k) (rounds n k F) a = first n (remainder a) := by
  funext i
  simp [Biased.residual,Biased.phaseRow,Orbit.powers,rounds,first,remainder,liftZ,phase]

end

end Symmetry
