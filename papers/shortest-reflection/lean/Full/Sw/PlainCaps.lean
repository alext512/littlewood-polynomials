import Sw.Survey

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Symmetry
set_option exponentiation.threshold 62000
variable {d n i k r q G L p j : ℕ} {μ : ℕ → ℕ} {u c : Seq ℝ} {g : Seq ℤ}

theorem Restriction.smaller (r : Restriction L k q n G μ) (e : i ≤ G) :
    Restriction L k q n i μ := by
  refine ⟨r.lower,r.upper,fun d hd he => ?_⟩
  apply le_trans _ (r.pay d hd he)
  exact sub_le_sub_right (add_le_add_right (show (i:ℝ) ≤ G by exact_mod_cast e) _) _

theorem plain_setting (hk : 0 < k) (hi : k ≤ 168781724) (nd : 61181 ≤ lg n) :
    Setting (2^88) k 1 n 30400 30224 ((k:ℝ)/14936) := by
  have a : (1:ℝ) ≤ k := by exact_mod_cast hk
  have b : (k:ℝ) ≤ 168781724 := by exact_mod_cast hi
  refine ⟨?_,?_,by positivity,?_,?_,?_,?_,?_⟩
  · rw [lg_bin]; norm_num
  · rw [lg_bin]; norm_num; linarith
  · linarith
  · intro j hd dv
    have := (mem_band.mp hd).1
    rw [Nat.dvd_one.mp dv] at this
    omega
  · rw [lg_bin]; norm_num; linarith
  · rw [lg_bin]; norm_num; linarith
  rw [lg_bin]; norm_num

theorem strict_power (h : 0 < d) : lg d < d := by
  refine lt_of_not_ge fun e => ?_
  have g : 2^d ≤ d := (lg_le_iff (by positivity) h).mp (by rwa [lg_bin])
  exact (not_lt.mpr g) Nat.lt_two_pow_self

theorem plain_limits (hk : 0 < k) (hi : k ≤ 168781724) (nd : 61181 ≤ lg n)
    (r : Restriction (2^88) k 1 n 30400 μ) :
    Limits (2^88) k (2^17) (2^18) 3 (3^8) cut3 μ := by
  rcases le_or_gt 11400 k with lo|lo
  · exact second_limits lo hi nd (one_dvd _) (r.smaller (by decide))
  have a := constrain (plain_setting hk hi nd) r (by decide)
  refine ⟨a.constant,?_⟩
  intro d hd live
  have dp := (mem_band.mp hd).1
  have dc : (d:ℝ) ≤ (d:ℝ)*μ d := by exact_mod_cast Nat.le_mul_of_pos_right d live
  have u : (k:ℝ)/14936 ≤ 1 := by
    have h : (k:ℝ) < 11400 := by exact_mod_cast lo
    linarith
  have z : (d:ℝ) ≤ lg d :=
    (dc.trans (a.bound d hd)).trans ((mul_le_mul_of_nonneg_left (charge_le dp)
      (by positivity : 0 ≤ (k:ℝ)/14936)).trans (mul_le_of_le_one_left (lg_pos d) u))
  exact False.elim ((not_lt.mpr z) (strict_power (by omega)))

theorem trimmed (hk : 0 < k) (hi : k ≤ 168781724) (nd : 61181 ≤ lg n)
    (r : Restriction (2^88) k 1 n 30400 μ) (hd : d ∈ band (2^88)) :
    μ d ≤ k/(1000*d.totient) := by
  rcases Nat.eq_zero_or_pos (μ d) with z|live
  · rw [z]; exact Nat.zero_le _
  have lh := plain_limits hk hi nd r
  have sz := (lh.test d hd live).1
  have t := plain_setting hk hi nd
  have a := constrain t r (by decide)
  obtain ⟨p,j,hp,eq,_⟩ := a.prime hd live
  obtain ⟨b,e⟩ := mem_band.mp hd
  have z := orders_mem.mpr (show 0 < d ∧ d ≤ 2^88 by omega)
  have ex : base k 1 d < μ d := by simp [base,b.ne',live]
  have pay := (spent t r z ex).trans (outer_bill a t.money hd hp eq)
  have dt := Nat.totient_pos.mpr (show 0 < d by omega)
  rw [le_div_iff₀ (by positivity),lg_bin] at pay
  have cl : lg p ≤ 18 := by
    have y : p ≤ d := by rw [eq]; exact Nat.le_self_pow (by omega) _
    have x := (lg_le (y.trans sz.le)).trans (lg_bin _).le
    exact_mod_cast x
  apply (Nat.le_div_iff_mul_le (by positivity)).mpr
  have h : (μ d:ℝ)*(1000*d.totient) ≤ k := by
    push_cast at pay
    linarith only [pay,Nat.cast_nonneg k (α:=ℝ),mul_le_mul_of_nonneg_left cl (Nat.cast_nonneg k)]
  exact_mod_cast h

end
end Shortest.Frequency
