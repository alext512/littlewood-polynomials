import LocalXII.Grade
import LocalXII.LogWidth
import LocalXII.Balance

namespace LocalXII
open Polynomial Finset SignReserve
noncomputable section

variable {d D n w : ℕ} {δ A : ℝ} {G : ℤ[X]}

/-- A common, deliberately loose polynomial for (2) and (3). -/
def P₀ (D : ℕ) := (2*(D:ℝ))^90

theorem poly_bounds (hd : 2 ≤ D) (dd : d ≤ D) :
    100*(D:ℝ)^9 ≤ P₀ D ∧ 32*(supportBase d:ℝ)^80 ≤ P₀ D := by
  let x := 2*(D:ℝ)
  have lo : 4 ≤ x := by unfold x; exact_mod_cast (show 4 ≤ 2*D by omega)
  have dx : (D:ℝ) ≤ x := by unfold x; linarith
  have bx : (supportBase d:ℝ) ≤ x := by
    unfold x
    exact_mod_cast (show supportBase d ≤ 2*D by unfold supportBase; omega)
  constructor
  · have one : (1:ℝ) ≤ x := by linarith
    have big : 100 ≤ x^81 := by
      exact le_trans (by norm_num : (100:ℝ) ≤ 4^4)
        ((pow_le_pow_left₀ (by norm_num) lo 4).trans
          (pow_le_pow_right₀ one (by decide : 4 ≤ 81)))
    change _ ≤ x^90
    rw [show (90:ℕ) = 81 + 9 by decide,pow_add]
    exact mul_le_mul big (pow_le_pow_left₀ (by positivity) dx _) (by positivity)
      (by positivity)
  · have big : 32 ≤ x^10 := (by norm_num : (32:ℝ) ≤ 4^10).trans
      (pow_le_pow_left₀ (by norm_num) lo _)
    change _ ≤ x^90
    rw [show (90:ℕ) = 10 + 80 by decide,pow_add]
    exact mul_le_mul big (pow_le_pow_left₀ (by positivity) bx _) (by positivity)
      (by positivity)

set_option maxRecDepth 3000 in
theorem poly_guards (hd : 2 ≤ D) (dd : d ≤ D) (u : 0 < δ) (le : δ ≤ 1) (a : 1 ≤ A)
    (bound : (w:ℝ) ≤ 4*(supportBase d:ℝ)^80*logSlack δ/δ)
    (pay : P₀ D * (A+logSlack δ) ≤ n*δ) :
    100*D^7 ≤ n ∧ 48*(D:ℝ)^9*A ≤ n*δ ∧ 4*w ≤ n := by
  have l := log_lower u le
  have lp : 0 ≤ logSlack δ := by linarith
  have p : 0 ≤ P₀ D := by unfold P₀; positivity
  obtain ⟨px,py⟩ := poly_bounds hd dd
  have left : 100*(D:ℝ)^9*A ≤ n*δ :=
    le_trans (mul_le_mul_of_nonneg_right px (by linarith : 0 ≤ A))
      ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right lp) p).trans pay)
  have right : 32*(supportBase d:ℝ)^80*logSlack δ ≤ n*δ :=
    le_trans (mul_le_mul_of_nonneg_right py lp)
      ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by linarith : 0 ≤ A)) p).trans pay)
  have hD : 1 ≤ (D:ℝ) := by exact_mod_cast (show 1 ≤ D by omega)
  refine ⟨?_,?_,?_⟩
  · have t0 : 100*(D:ℝ)^7 ≤ (n:ℝ) := calc
      _ ≤ 100*(D:ℝ)^9 := by exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD (by decide : 7 ≤ 9)) (by norm_num)
      _ ≤ 100*(D:ℝ)^9*A := le_mul_of_one_le_right (by positivity) a
      _ ≤ n*δ := left
      _ ≤ n := mul_le_of_le_one_right (by positivity) le
    exact_mod_cast t0
  · exact le_trans (by gcongr; linarith) left
  · rw [le_div_iff₀ u] at bound
    have t : 4*(w:ℝ) ≤ (n:ℝ) := by
      apply le_of_mul_le_mul_right _ u
      have nn : 0 ≤ (supportBase d:ℝ)^80*logSlack δ :=
        mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) lp
      linarith only [nn,bound,right]
    exact_mod_cast t

theorem poly_rows (hd : 2 ≤ D) (dd : d ≤ D) (rank : G.natDegree ≤ D)
    (u : 0 < δ) (le : δ ≤ 1) (a : 1 ≤ A)
    (bound : (w:ℝ) ≤ 4*(supportBase d:ℝ)^80*logSlack δ/δ) :
    errorBound G w + 4*(D:ℝ)^9*A ≤ P₀ D * (A+logSlack δ/δ) := by
  obtain ⟨px,py⟩ := poly_bounds hd dd
  have rx : (G.natDegree:ℝ) ≤ (D:ℝ)^9 :=
    (Nat.cast_le.mpr rank).trans (by exact_mod_cast Nat.le_self_pow (by decide : 9 ≠ 0) D)
  have ya := mul_le_mul_of_nonneg_right px (by linarith : 0 ≤ A)
  have yb : 8*(w:ℝ) ≤ P₀ D * (logSlack δ / δ) := by
    have nn := log_lower u le
    have ll : 0 ≤ logSlack δ := by linarith
    refine le_trans (mul_le_mul_of_nonneg_left bound (by norm_num : (0:ℝ) ≤ 8)) ?_
    exact le_trans (le_of_eq (by ring : 8*(4*(supportBase d:ℝ)^80*logSlack δ/δ) =
      32*(supportBase d:ℝ)^80*(logSlack δ/δ))) (mul_le_mul_of_nonneg_right py (by positivity))
  have rr := rx.trans (le_mul_of_one_le_right (by positivity) a)
  unfold errorBound
  linarith [Nat.cast_nonneg (α:=ℝ) G.natDegree]

end
end LocalXII
