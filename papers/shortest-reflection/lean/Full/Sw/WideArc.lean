import Sw.WideTies

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Wide
open Real Symmetry

variable {n k r d j m q Q : ℕ} {u c : Seq ℝ} {g : Seq ℤ} {bad : Finset ℕ}
    {x y z : ℝ}

set_option exponentiation.threshold 6000000

variable {w : Seq ℝ} {Y : ℤ[X]} {u' v' : Biased.Bias n} {g' : Fin n → ℤ}
    {σ : ℤ} {V : Biased.Table n d} {a : Biased.Mode d Q}

open Criteria Criteria.Coins
variable {Y' : Fin n → ℤ} {W : Biased.Bias (m+m)}
  {A : Biased.Table (m+m) d} {Z : Fin (m+m) → ℤ}

theorem real_of_arg (z : Fin n → ℂ) (pos : ∀ i, 0 < (z i).re)
    (arc : ∑ i, |(z i).arg| < 1) : 0 < (∏ i, z i).re := by
  have b := lt_of_le_of_lt (abs_sum_le_sum_abs (fun i => (z i).arg) univ) arc
  have k := abs_lt.mp b
  have two_lt_pi : 2 < π := by
    have e := Biased.sine_upper (π/6)
    have p := Real.pi_pos
    rw [sin_pi_div_six,abs_of_pos (by norm_num),abs_of_pos (by positivity)] at e
    linarith
  have h : 0 < cos (∑ i, (z i).arg) :=
    cos_pos_of_mem_Ioo ⟨by linarith only [k.1,two_lt_pi],by linarith only [k.2,two_lt_pi]⟩
  have g : 0 < ∏ i, ‖z i‖ := prod_pos fun i _ =>
    lt_of_lt_of_le (pos i) ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  have eq : ∏ i, z i = ∏ i, ((‖z i‖:ℂ)*Biased.cis (z i).arg) :=
    prod_congr rfl fun i _ => (Complex.norm_mul_exp_arg_mul_I _).symm
  rw [eq,prod_mul_distrib,←Biased.cis_sum,←Complex.ofReal_prod,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Biased.cis_re]
  exact mul_pos g h

theorem point {b t : ℝ} (p : |b| ≤ 1) (τ : |t| < exp (-21000)) (l : 0 ≤ x)
    (h : |t| ≤ x) :
    0 < (Biased.centered b (π*t)).re ∧
    |(Biased.centered b (π*t)).arg| ≤ 100*x*(prob b*(1-prob b)*t^2) := by
  have e : 0 ≤ prob b*(1-prob b) := by
    rw [show prob b*(1-prob b) = Biased.variance b / 4 by unfold prob Biased.variance; ring]
    exact div_nonneg (Biased.var_nonneg p) (by norm_num)
  have f := re_point p τ
  have u := im_point p t
  rw [pow_succ,sq_abs] at u
  have w := mul_le_mul_of_nonneg_left h (show 0 ≤ prob b*(1-prob b)*t^2 by positivity)
  have y : 0 ≤ x*(prob b*(1-prob b)*t^2) := by positivity
  exact ⟨lt_of_lt_of_le (by norm_num) f,by linarith only [angle_factor f,u,w,y]⟩

theorem arc (pn : 2^5703028 ≤ n) (hi : k ≤ 1028812880431)
    {w u : Biased.Bias m} (bd : Biased.bounded w)
    (tiny' : ∀ i, |u i| ≤ √(limit n)) (lo : variation w u ≤ cost n k) :
    (∑ i, |(core w u i).arg| ≤ 100*√(limit n)*variation w u) ∧
    100*√(limit n)*variation w u < 1 ∧ 0 < (∏ i, core w u i).re := by
  have p := fun i => point (bd i) ((tiny' i).trans_lt (angle_tiny pn)) (Real.sqrt_nonneg _) (tiny' i)
  have v := sum_le_sum (s:=univ) (fun i _ => (p i).2)
  rw [←mul_sum] at v
  have e := lt_of_le_of_lt (mul_le_mul_of_nonneg_left lo
    (by positivity : 0 ≤ 100*√(limit n))) (tiny_cost pn hi)
  exact ⟨v,e,real_of_arg _ (fun i => (p i).1) (v.trans_lt e)⟩

end Wide

end
end Shortest.Frequency
