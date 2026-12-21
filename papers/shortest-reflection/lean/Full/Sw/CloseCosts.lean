import Sw.DoubleMode

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Symmetry
namespace Criteria

variable {n m k Q d L r : ℕ} {u w : Biased.Bias n} {x g : Fin n → ℤ}
  {V : Biased.Table n k}

theorem exp_small : Real.exp (-21000) < ((2:ℝ)^100)⁻¹ := by
  rw [←Real.exp_log (by positivity : 0 < ((2:ℝ)^100)⁻¹),Real.exp_lt_exp,Real.log_inv,Real.log_pow]
  push_cast
  linarith [real_two.2]

def Meets (V : Biased.Table n k) (Q : ℕ) (w : Biased.Bias n) (x : Fin n → ℤ) : Prop :=
  ∀ a : Biased.Mode k Q, Close (angles V a) →
    (∀ i, |angles V a i| < Real.exp (-21000)) ∧ ∑ i, angles V a i*(w i-(x i:ℝ)) = 0

def Interior (w : Biased.Bias n) : Prop := ∀ i, |w i| ≤ 15/16

theorem Interior.bounded (z : Interior w) : Biased.bounded w :=
  fun i => le_trans (z i) (by norm_num)

theorem variance_lower {t : ℝ} (a : |t| ≤ 15/16) :
    1/40 ≤ ((1+t)/2)*(1-(1+t)/2) ∧ 1/10 ≤ Biased.variance t := by
  have b := pow_le_pow_left₀ (abs_nonneg _) a 2
  rw [sq_abs] at b
  unfold Biased.variance
  constructor <;> linarith

theorem low_energy (bd : Interior w) (price : Biased.energy w u ≤ 2^73) :
    ∑ i, u i^2 ≤ 2^81 := by
  calc
    _ ≤ 10*Biased.energy w u := by
      rw [Biased.energy,mul_sum]
      apply sum_le_sum
      intro i _
      rw [←mul_assoc]
      exact le_mul_of_one_le_left (sq_nonneg _) (by linarith [(variance_lower (bd i)).2])
    _ ≤ 10*2^73 := mul_le_mul_of_nonneg_left price (by norm_num)
    _ ≤ _ := by norm_num

def Valid (V : Biased.Table n k) (Q : ℕ) (w : Biased.Bias n) (x : Fin n → ℤ) : Prop :=
  ∀ a : Biased.Mode k Q, Biased.energy w (frac V a) ≤ 2^73 →
    (∀ i, |frac V a i| < Real.exp (-21000)) ∧
    ∑ i, w i*frac V a i = ∑ i, (x i:ℝ)*frac V a i

theorem Meets.use (z : Meets V Q w x) (p : 0 < Q) (a : Biased.Mode k Q)
    (low : Close (frac V a)) :
    (∀ i, |frac V a i| < Real.exp (-21000)) ∧
    ∑ i, w i*frac V a i = ∑ i, (x i:ℝ)*frac V a i := by
  rw [same_angle p] at low ⊢
  obtain ⟨g,b⟩ := z _ low
  refine ⟨g,sub_eq_zero.mp ?_⟩
  rw [←sum_sub_distrib,←b]
  exact sum_congr rfl fun _ _ => by ring

theorem Meets.valid (z : Meets V Q w x) (p : 0 < Q) (bd : Interior w) : Valid V Q w x :=
  fun a h => z.use p a ((low_energy bd h).trans (by norm_num : (2:ℝ)^81 ≤ 2^82))

end Criteria

end
end Shortest.Frequency
