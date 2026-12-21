import Sw.BitAverage

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Symmetry
namespace Criteria
namespace Coins
open Biased Real
variable {n m k Q : ℕ} {u w : Bias n} {x y : Fin n → ℤ}
  {V : Table n k} {a : Mode k Q}

theorem paper_18 (p : 0 < Q) (eq : matchMean V w x)
    (bd : Biased.bounded w) (b : Biased.budget V Q) :
    (mass V w x:ℂ) = (∑ a : Mode k Q, term V w x a) / (Q:ℂ)^k := by
  rw [eq_div_iff (pow_ne_zero _ (Nat.cast_ne_zero.mpr p.ne'))]
  simp only [expectation]
  rw [sum_comm,mass,Complex.ofReal_sum,sum_mul]
  apply sum_congr rfl
  intro s _
  rw [←mul_sum,selector p V s x (within bd eq b s)]
  split <;> simp

theorem raw_factor (w t : ℝ) :
    (1-(prob w:ℂ)+(prob w:ℂ)*cis (2*π*t)) =
      cis (π*t) * Biased.factor w (π*t) := by
  rw [bit_factor,Biased.factor,mul_sum]
  apply sum_congr rfl
  intro b _
  rw [mul_left_comm (cis (π*t)),←cis_add]
  have z : ((2:ℝ)*(bit b:ℝ))=1+(sign b:ℝ) := by exact_mod_cast signs_eq b
  rw [show 2*π*bit b*t = π*t + (sign b:ℝ)*(π*t) by
    linarith only [congrArg (· * (π*t)) z]]

def variation (w u : Bias n) : ℝ := ∑ i, prob (w i)*(1-prob (w i))*u i^2

theorem conversion (w u : Bias n) : Biased.energy w u = 4*variation w u := by
  rw [Biased.energy,variation,mul_sum]
  exact sum_congr rfl fun _ _ => by unfold variance prob; ring

theorem decay (bd : Biased.bounded w) (x : Fin n → ℤ) (V : Table n k)
    (a : Mode k Q) :
    ‖term V w x a‖ ≤ exp (-8*variation w (angles V a)) := by
  rw [show -8*variation w (angles V a) = -2*Biased.energy w (angles V a) by rw [conversion]; ring]
  rw [term,norm_mul,cis_norm,one_mul,norm_prod,Biased.energy,mul_sum,Real.exp_sum]
  apply prod_le_prod (fun _ _ => norm_nonneg _)
  intro j _
  rw [raw_factor,norm_mul,cis_norm,one_mul]
  exact single_decay (bd j) (abs_le.mpr ⟨by rw [←neg_div]; exact (Criteria.centered _).1,(Criteria.centered _).2.le⟩)

end Coins
end Criteria

end
end Shortest.Frequency
