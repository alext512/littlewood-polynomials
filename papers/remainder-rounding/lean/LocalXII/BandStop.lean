import LocalXII.BinarySize
import LocalXII.EncodedQ

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Cost
open SignReserve Schedule Compression
open scoped Classical
variable {n d s j D u v q b : ℕ} {m g : ℕ → ℕ} {mode : Option ℤ}
  {L P G T : ℤ[X]} {A B W : ℝ[X]} {x y : ℝ}

open Circuit

theorem Precise.sum {α : Type} (c : Circle D P) (I : Finset α) (f : α → Residue P)
    (h : ∀ i ∈ I, Precise c.monic q b (f i)) :
    Precise c.monic q (b+I.card) (∑ i ∈ I, f i) := by
  unfold Precise
  rw [_root_.map_sum]
  constructor
  · intro j
    rw [finset_sum_coeff]
    exact whole_sum _ _ (fun i hi => (h i hi).1 j)
  · intro j
    rw [finset_sum_coeff,pow_add,mul_comm]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    apply (sum_le_sum (fun i hi => (h i hi).2 j)).trans
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast (Nat.lt_two_pow_self (n:=I.card)).le) (by positivity)

def portion (P : ℤ[X]) {s : ℕ} (sp : 0 < s) (j D n w : ℕ) (g : ℕ → ℕ)
    (A : ℝ[X]) (z : Band j D) :=
  runBand sp j D n w z (pins (rep P) s j D n g A) ()

theorem portion_exact {s : ℕ} (sp : 0 < s) (j D n w : ℕ) (g : ℕ → ℕ)
    (P : ℤ[X]) (A : ℝ[X]) (z : Band j D)
    (fit : stride n j*z.1.val + z.2.val ≤ n) :
    portion P sp j D n w g A z =
      rep P (part s w (Compression.amplitude s j (stride n j) A)
        (stride n j*z.1.val + z.2.val) (n/2) (Compression.weight s D j g z.1.val z.2.val)) := by
  have h : Loaded s (.inl none) (fun i => .inl (some i)) (pins (rep P) s j D n g A)
      (rep P) (Compression.amplitude s j (stride n j) A) := ⟨rfl,fun _ => rfl⟩
  have low : 2*n < 2^Spec.digits n := Nat.lt_pow_succ_log_self (by decide) _
  exact (term_eq sp h (w:=.inr z) (R:=n/2) (c:=Compression.weight s D j g z.1.val z.2.val)
    rfl w (Spec.digits n) (stride n j*z.1.val+z.2.val)).trans
    (load_exact _ _ _ _ _ _ _ _ (by omega) (by omega))

theorem starts (hd : 1 ≤ D) (long : 100*D^7 ≤ n) (hj : j ≤ D) (z : Band j D) :
    stride n j*z.1.val + z.2.val ≤ n := by
  have h := fits_wave hd long hj
  rw [mul_comm (stride n j)]
  have l := Nat.mul_le_mul_right (stride n j) (Nat.le_of_lt_succ z.1.isLt)
  have := z.2.isLt
  omega

end Cost

end
end LocalXII
