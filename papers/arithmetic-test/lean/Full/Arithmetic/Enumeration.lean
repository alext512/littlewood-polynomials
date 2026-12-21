import Arithmetic.ExactTests
import Mathlib.Tactic.IntervalCases

/-! Trial division can stop at an explicit bound. The proof that no
positive multiplicity lies outside the list includes the two small
blocks where the cap can reach or exceed the right endpoint. -/
namespace Arithmetic
open Finset Polynomial
noncomputable section

variable {m d k j u v : ℕ} {a : ℝ}

theorem log_two_sqrt (hd : 16 ≤ d) :
    Real.log d ≤ Real.sqrt d * Real.log 2 := by
  have hd' : (16:ℝ) ≤ d := by exact_mod_cast hd
  have hh : 4 ≤ Real.sqrt d := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
  have he := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt d / 4 by linarith)
  rw [Real.log_div (by linarith) (by norm_num),Real.log_sqrt (by positivity),
    show (4:ℝ) = 2^2 by norm_num,Real.log_pow,Nat.cast_ofNat] at he
  nlinarith only [he,hh,mul_le_mul_of_nonneg_left
    (by linarith [Real.log_two_gt_d9] : (1:ℝ)/2 ≤ Real.log 2) (by linarith : 0 ≤ Real.sqrt d-4)]

theorem trial_bound (hm : 0 < m) (ha : 0 < a) (hd : 16 ≤ d)
    (hh : d ∈ retained m k a) : (d:ℝ) ≤ (2*k/(a*m:ℝ))^2 := by
  obtain ⟨hp,he⟩ := (mem_retained hm ha).mp hh
  have hφ : (0:ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hp.pos
  have hl := (Real.log_le_log (by exact_mod_cast Nat.minFac_pos d)
    (by exact_mod_cast Nat.minFac_le hp.pos : (d.minFac:ℝ) ≤ d)).trans (log_two_sqrt hd)
  have h₂ : (d:ℝ) ≤ 2*d.totient := by exact_mod_cast twice_totient hp
  have hlog := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hr := Real.sqrt_pos.mpr (by exact_mod_cast hp.pos : (0:ℝ) < d)
  have hh' : Real.sqrt d ≤ 2*k/(a*m:ℝ) := by
    apply (le_div_iff₀ (by positivity)).mpr
    apply le_of_mul_le_mul_right _ (mul_pos hr hlog)
    rw [score,le_div_iff₀ hφ,scale_eq] at he
    have hu := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ a*m*Real.log 2)
    have ht := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) k)
    have hs := congrArg (fun y : ℝ => y * (a*m*Real.log 2)) (Real.sq_sqrt (Nat.cast_nonneg d))
    dsimp only at hs
    linarith only [hu,ht,he,hs]
  exact (Real.sq_sqrt (Nat.cast_nonneg d)).symm.le.trans
    (pow_le_pow_left₀ hr.le hh' 2)

theorem square_block (hm : 4 ≤ m) : m^2 ≤ block m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ i hi ih =>
    rw [block_succ]
    nlinarith

theorem cost_first (hm : 2 ≤ m) (hk : k ≤ cap m) (hj : 0 < j) (hjk : j ≤ k) :
    2*(block m:ℝ) ≤ cost m j := by
  by_cases hh : j ≤ 2*block m
  · rw [← cost_one]
    exact cost_mono hj hh
  have he := (hjk.trans hk).trans (cap_upper hm)
  by_cases h4 : 4 ≤ m
  · have := square_block h4
    omega
  interval_cases m
  · norm_num [block] at he hh
    omega
  · norm_num [block] at he hh
    interval_cases j <;> norm_num [cost,block,Nat.factorial]

theorem outside_zero (hm : 2 ≤ m) (hk : k ≤ cap m) (ha : Allowed m a)
    (hd : IsPrimePow d) (hn : d ∉ retained m k a) : mult m k d = 0 := by
  have h0 : 0 < m := by omega
  have he := lt_of_not_ge fun hs =>
    hn ((mem_retained h0 ((eps_pos hm).trans_le ha.1)).mpr ⟨hd,hs⟩)
  have hu := he.trans_le (mul_le_of_le_one_left (scale_pos h0).le (ha.2.trans (by norm_num)))
  have hh := Real.exp_lt_exp.mpr hu
  rw [scale,Real.exp_log (by exact_mod_cast block_pos _)] at hh
  apply Nat.eq_zero_of_le_zero
  apply Finset.sup_le
  intro i hi
  obtain ⟨hik,hi⟩ := mem_orders.mp hi
  by_contra! h
  have hl := cost_first hm hk (show 0 < i from h) hik
  linarith [Nat.cast_nonneg (α := ℝ) (block m)]

def trialEnd (m k u v : ℕ) := max 15 ((2*k*v)^2 / (u*m)^2)

def trial (m k u v : ℕ) := (range (trialEnd m k u v + 1)).filter fun d =>
  IsPrimePow d ∧ (block m)^(u*d.totient) ≤ d.minFac^(k*v)

def multiplicity (m k d : ℕ) := ((range (k+1)).filter fun j =>
  (2*block m)^(j*d.totient) < d.minFac^k * j.factorial^d.totient).sup id

theorem trial_eq (hm : 0 < m) (hu : 0 < u) (hv : 0 < v) (k : ℕ) :
    trial m k u v = retained m k ((u:ℝ)/v) := by
  ext d
  rw [trial,mem_filter,mem_range,Nat.lt_succ_iff,← retained_rational hm hu hv]
  refine and_iff_right_of_imp ?_
  intro hd
  by_cases h : d ≤ 15
  · exact h.trans (le_max_left _ _)
  have he := trial_bound hm (by positivity) (by omega) hd
  have he' : (d:ℝ) * ((u:ℝ)*m)^2 ≤ (2*(k:ℝ)*v)^2 := by
    rw [div_mul_eq_mul_div,div_div_eq_mul_div,div_pow,le_div_iff₀ (by positivity)] at he
    exact he
  exact ((Nat.le_div_iff_mul_le (by positivity : 0 < (u*m)^2)).mpr
    (by exact_mod_cast he')).trans (le_max_right _ _)

theorem trial_full (hm : 2 ≤ m) (k : ℕ) :
    trial m k 1 (16*height m) = retained m k (eps m) := by
  have hh := height_pos hm
  rw [trial_eq (by omega) (by decide) (by positivity)]
  simp [eps]

theorem trial_size (hm : 2 ≤ m) (hk : k ≤ cap m) :
    trialEnd m k 1 (16*height m) ≤ 4096 * m^6 := by
  have he : height m ≤ m :=
    (height_le_iff m m).mpr ((Nat.log_le_self _ _).trans (Nat.le_pow (by decide)))
  apply max_le
  · have := pow_pos (show 0 < m by omega) 6
    omega
  · refine (Nat.div_le_self _ _).trans ?_
    have h := cap_upper hm
    calc
      _ ≤ (2 * (2*m^2) * (16*m))^2 := by gcongr; exact hk.trans h
      _ = 4096 * m^6 := by ring

theorem orderPoly_integer (hm : 2 ≤ m) (hk : k ≤ cap m) (ha : Allowed m a) :
    orderPoly m k = (X-1)^k * ∏ d ∈ retained m k a, cyclotomic d ℤ ^ multiplicity m k d := by
  have hs : ∀ d ∈ retained m k a, IsPrimePow d := fun _ hd => powers_primePow hd
  rw [orderPoly_eq _ hs (fun d hd h => of_not_not fun hn =>
    (ne_of_gt h) (outside_zero hm hk ha hd hn))]
  exact congrArg _ (prod_congr rfl fun d hd => congrArg (fun j => cyclotomic d ℤ ^ j)
    (mult_integer (hs d hd) m k))

end
end Arithmetic
