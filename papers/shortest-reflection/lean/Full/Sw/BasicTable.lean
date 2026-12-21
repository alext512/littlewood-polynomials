import Sw.OffSites
import Sw.Target

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Symmetry

/-! The integer power table, the exact finite modulus and a single
choice of integral correction at every site and frequency. -/

variable {n k F : ℕ}
def naturalTable (n k : ℕ) : Biased.Table n k := fun i j => (i.val:ℤ)^j.val

def phase (a : Biased.Mode k F) (i : ℕ) : ℝ :=
  (2/(F:ℝ)) * ∑ t : Fin k, ((a t).val : ℝ) * (i:ℝ)^t.val
def offsets (a : Biased.Mode k F) : Seq ℤ :=
  fun i => -⌊phase a i + 1/2⌋
def remainder (a : Biased.Mode k F) : Seq ℝ :=
  phase a + liftZ (offsets a)
def first (n : ℕ) {R : Type} (u : Seq R) (i : Fin n) : R := u i.val
def rounds (n k F : ℕ) : Biased.Rounding n k F :=
  fun a => first n (offsets a)

theorem power_budget (hn : 2 ≤ n) (k : ℕ) :
    Biased.budget (naturalTable n k) (n^(k+1)) := by
  intro t
  calc
    _ ≤ ∑ _ : Fin n, ((n:ℤ)^t.val) := by
      apply sum_le_sum
      intro i _
      unfold naturalTable
      rw [abs_of_nonneg (by positivity)]
      exact_mod_cast Nat.pow_le_pow_left i.isLt.le t.val
    _ = (n:ℤ)^(t.val+1) := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,pow_succ']
    _ < _ := by
      exact_mod_cast Nat.pow_lt_pow_right (by omega : 1 < n) (Nat.succ_lt_succ t.isLt)

theorem modulus_two (hn : 2 ≤ n) (k : ℕ) : 2 ≤ n^(k+1) := by
  apply hn.trans
  simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < n) (by omega : 1 ≤ k+1)

theorem phase_plain (a : Biased.Mode k F) :
    Plain k (remainder a - liftZ (offsets a)) := by
  rw [remainder,add_sub_cancel_right]
  exact powers_plain univ _ (fun t : Fin k => ((a t).val:ℝ)) Fin.val fun i _ => i.isLt

theorem nearest_bound (a : Biased.Mode k F) (i : ℕ) : |remainder a i| ≤ 1/2 := by
  have p := Int.floor_le (phase a i + 1/2)
  have q := Int.lt_floor_add_one (phase a i + 1/2)
  simp only [remainder,Pi.add_apply,offsets,liftZ,Int.cast_neg]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem residual_eq (a : Biased.Mode k F) (n : ℕ) :
    Biased.residual (naturalTable n k) (rounds n k F) a = first n (remainder a) := by
  funext i
  simp [Biased.residual,Biased.phaseRow,naturalTable,rounds,first,remainder,liftZ,phase]

def decode (x : Biased.Sample n) (i : ℕ) : ℤ :=
  if hi : i < n then Biased.sign (x ⟨i,hi⟩) else 0

theorem signs_decode (x : Biased.Sample n) : Reflection.Signs n (decode x) := by
  intro i hi
  simp only [decode, dif_pos hi, Biased.sign]
  split <;> simp

theorem zero_decode {x : Biased.Sample n} (h : Biased.ZeroEvent (naturalTable n k) x) :
    Reflection.Vanishes n k (decode x) := by
  intro i hi
  have eq (t : Fin k) : Biased.output (naturalTable n k) x t = Obstruction.moment n (decode x) t := by
    rw [Obstruction.moment, ← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro j _
    simp [naturalTable,decode]
  exact (eq ⟨i,hi⟩).symm.trans (h _)

end
end Shortest.Frequency
