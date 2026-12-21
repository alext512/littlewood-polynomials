import Sw.KeepTerms
import Sw.PaperLog

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Symmetry
set_option exponentiation.threshold 62000
variable {d n i k r q G L p j : ℕ} {μ : ℕ → ℕ} {u c : Seq ℝ} {g : Seq ℤ}

theorem paper_26 (hk : 0 < k) (hi : k ≤ 168781724) (nd : 61181 ≤ lg n)
    (r : Restriction (2^88) k 1 n 30400 μ) (hd : d ∈ band (2^88))
    (hp : Nat.Prime p) (eq : d = p^(j+1)) :
    (d.totient:ℝ)*μ d ≤ k*Real.log p / 20685 ∧
    (k:ℝ)*Real.log p/20685 < 8200*Real.log p := by
  have lp : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  have kp : (k:ℝ) ≤ 168781724 := by exact_mod_cast hi
  refine ⟨?_,by linarith only [lp,mul_le_mul_of_nonneg_right kp lp.le]⟩
  rcases Nat.eq_zero_or_pos (μ d) with z|live
  · rw [z,Nat.cast_zero,mul_zero]
    positivity
  have t := plain_setting hk hi nd
  have a := constrain t r (by decide)
  obtain ⟨b,e⟩ := mem_band.mp hd
  have z := orders_mem.mpr (show 0 < d ∧ d ≤ 2^88 by omega)
  have ex : base k 1 d < μ d := by simp [base,b.ne',live]
  have pay := (spent t r z ex).trans (outer_bill a t.money hd hp eq)
  have dt := Nat.totient_pos.mpr (show 0 < d by omega)
  rw [le_div_iff₀ (by positivity),lg_bin,lg,←mul_div_assoc,le_div_iff₀ log2pos] at pay
  push_cast at pay
  linarith only [pay,mul_le_mul_of_nonneg_left real_two.1.le
    (by positivity : 0 ≤ (d.totient:ℝ) * μ d),show 0 ≤ (d.totient:ℝ)*μ d by positivity]

theorem plain_phase (lo : 0 < k) (hi : k ≤ 168781724) (hn : 2^61181 ≤ n)
    (f : Plain k (u - liftZ g)) (near : ∀ i < n, |u i| ≤ 1/2)
    (budget : energy n u ≤ 2^82) :
    (∀ i < n, |u i| < Real.exp (-21000)) ∧ ∃ U : Seq ℝ, (∀ i < n, U i = u i) ∧
    act (kept frame3 k) U = 0 := by
  have y := (lg_bin _).ge.trans (lg_le hn)
  have z : ((61181:ℕ):ℝ) = 61181 := by norm_num
  rw [z] at y
  have wide : 12*(2^88)^4 ≤ n :=
    le_trans (by decide : 12*(2^88)^4 ≤ 2^360)
      ((Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 360 ≤ 61181)).trans hn)
  obtain ⟨A,s⟩ := blade_exists k 1 one_pos (by decide) (hi.trans (by decide))
  have a : surplus n u ∅ ≤ 2^82 := by simpa [surplus,energy] using budget
  obtain ⟨U,μ,e,b,r,h⟩ := characterize s lo one_pos (by decide) (hi.trans (by decide)) wide
    (u:=u) (g:=g) (show Repeats 1 0 by intro j; rfl) (by simpa only [sub_zero] using f)
    near (empty_subset _) (by simp) a (power_slack hn) (inverse_tiny (by decide))
  exact ⟨fun i hi => by rw [←e i hi]; exact (b i hi).trans_lt sup_margin,
    U,e,act_kill (trim_uses lo hi y r) h⟩

end
end Shortest.Frequency
