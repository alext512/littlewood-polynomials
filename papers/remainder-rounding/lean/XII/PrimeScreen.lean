import XII.Window
import XII.Forcing

/-! An entirely integer preliminary prime screen, and forcing above the constant 4 in (9). -/
namespace XII
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

variable {n k p : ℕ} {H : ℤ[X]}

def Screen (n k : ℕ) : Prop :=
  ∀ p : ℕ, p ≤ 2*Nat.clog 2 n → p.Prime → ¬ 2 ∣ p → n^(p-1) < p^k → p ∣ n

theorem prime_test (hn : 0 < n) (hp : p.Prime) :
    Real.log n < score k p ↔ n^(p-1) < p^k := by
  have hφ : 0 < p-1 := by have := hp.two_le; omega
  have hp0 := hp.pos
  rw [score,hp.minFac_eq,Nat.totient_prime hp,lt_div_iff₀ (by positivity),mul_comm,
    ← Real.log_pow,← Real.log_pow,Real.log_lt_log_iff (by positivity) (by positivity)]
  norm_cast

theorem Littlewood.screen (h : Littlewood n H) (hk : 0 < k) (hn : k < n)
    (ho : (X-1)^k ∣ H) : Screen n k :=
  fun _ _ hp he hu => h.odd_power hk hn ho hp.isPrimePow he ((prime_test (hk.trans hn) hp).mpr hu)

theorem log_ratio (hp : p.Prime) {x : ℝ} (hx : (p:ℝ) ≤ x) :
    (p:ℝ) * Real.log x ≤ 2*x*Real.log p := by
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0:ℝ) < p := by linarith
  have hl := Real.log_le_sub_one_of_pos (div_pos (hp0.trans_le hx) hp0)
  rw [Real.log_div (hp0.trans_le hx).ne' hp0.ne',le_sub_iff_add_le,le_div_iff₀ hp0] at hl
  have hh : (1:ℝ) ≤ 2*Real.log p := by
    linarith [Real.log_le_log (by norm_num : (0:ℝ)<2) hp',Real.log_two_gt_d9]
  linarith [mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hx),
    mul_nonneg hp0.le (Real.log_natCast_nonneg p)]

theorem above_forces (hp : p.Prime) (hu : (p:ℝ) ≤ 2*Real.log n) (hk : ¬InWindow 4 n k) :
    Real.log n < score k p := by
  have hφ := Nat.totient_pos.mpr hp.pos
  have hv : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hh : (p.totient:ℝ) ≤ p := by exact_mod_cast Nat.totient_le p
  have hg : (0:ℝ) < Real.log n := by linarith
  rw [score,hp.minFac_eq,lt_div_iff₀ (by positivity)]
  apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ 4*Real.log n by positivity)
  unfold InWindow at hk
  have he := mul_lt_mul_of_pos_right (lt_of_not_ge hk) hv
  linarith [mul_le_mul_of_nonneg_right (log_ratio hp hu) (Nat.cast_nonneg (α:=ℝ) k),
    mul_le_mul_of_nonneg_left hh (sq_nonneg (Real.log n))]

theorem ceil_screen (hn : 0 < n) : 2*Real.log n ≤ (2*Nat.clog 2 n:ℕ) := by
  have hh : (n:ℝ) ≤ 2^Nat.clog 2 n := by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) n
  have he := Real.log_le_log (by exact_mod_cast hn) hh
  rw [Real.log_pow] at he
  push_cast
  linarith [mul_le_mul_of_nonneg_left (show Real.log 2 ≤ 1 by linarith [Real.log_two_lt_d9])
    (Nat.cast_nonneg (α:=ℝ) (Nat.clog 2 n))]

theorem big_base {d m : ℕ} (hm : 16 ≤ m) (hd : d < m) (hp : IsPrimePow d)
    (hb : ⌈Real.sqrt m⌉₊ ≤ d.minFac) : d.Prime ∧ ¬2 ∣ d := by
  have hm' : (16:ℝ) ≤ m := by exact_mod_cast hm
  have hs : Real.sqrt m ≤ d.minFac := (Nat.le_ceil _).trans (by exact_mod_cast hb)
  have h4 : 4 ≤ d.minFac := by
    have hu : (4:ℝ) ≤ Real.sqrt m := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
    exact_mod_cast hu.trans hs
  refine ⟨?_,fun h => by have := Nat.minFac_le_of_dvd (by decide : 2 ≤ 2) h; omega⟩
  have hv : m ≤ d.minFac^2 := by exact_mod_cast (Real.sqrt_le_iff.mp hs).2
  obtain ⟨q,j,hq,rfl⟩ := power_cases hp
  rw [minFac_pow_succ hq] at hv
  by_cases e : j = 0
  · simpa [e]
  have := Nat.pow_le_pow_right hq.pos (by omega : 2 ≤ j+1)
  omega

theorem screen_window :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, Screen n k → InWindow 4 n k := by
  let M (n : ℕ) := ⌈2*Real.log n⌉₊
  have hm : Tendsto M atTop atTop :=
    tendsto_nat_ceil_atTop.comp (logN_top.const_mul_atTop (by norm_num : (0:ℝ) < 2))
  filter_upwards [eventually_gt_atTop 0,hm.eventually mass_lower,
    hm.eventually (eventually_ge_atTop 16),
    hm.eventually (eventually_log_sqrt (by norm_num : (0:ℝ) < 1/100))]
    with n hn hmass hm16 hlog
  intro k hs
  by_contra ht
  let m := M n
  have hm' : (16:ℝ) ≤ m := by exact_mod_cast hm16
  have hm0 : 0 < m := (by decide : 0 < 16).trans_le hm16
  have hhigh : mass ((range m).filter (fun d => ⌈Real.sqrt m⌉₊ ≤ d.minFac)) ≤ Real.log n := by
    refine mass_le_log hn ?_
    intro d hd hp
    obtain ⟨hd,hb⟩ := mem_filter.mp hd
    have hu : d < m := mem_range.mp hd
    obtain ⟨hp',he⟩ := big_base hm16 hu hp hb
    have hv : (d:ℝ) ≤ 2*Real.log n := (Nat.lt_ceil.mp hu).le
    exact hs _ (by exact_mod_cast hv.trans (ceil_screen hn)) hp' he
      ((prime_test hn hp').mp (above_forces hp' hv ht))
  have hsqrt : (1:ℝ) ≤ Real.sqrt m :=
    (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
  have he : (⌈Real.sqrt m⌉₊ : ℝ) ≤ 2 * Real.sqrt m :=
    (Nat.ceil_lt_add_one (Real.sqrt_nonneg _)).le.trans (by linarith)
  have hsmall : (⌈Real.sqrt m⌉₊ : ℝ) * Real.log m ≤ (m : ℝ) / 50 := by
    have h := mul_le_mul he hlog (Real.log_nonneg (by linarith)) (by positivity)
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ m by positivity)]
  have he' := (mass_small_le hm0 (s:=range m) (fun d hd => (mem_range.mp hd).le)
    ⌈Real.sqrt m⌉₊).trans hsmall
  have hw : (19:ℝ)/20 * m ≤ mass (range m) := hmass
  rw [mass_split _ ⌈Real.sqrt m⌉₊] at hw
  have hh : 2*Real.log n ≤ m := Nat.le_ceil _
  linarith

theorem Littlewood.strict (h : Littlewood n H) (ho : (X-1)^k ∣ H) : k < n := by
  have hpoly : Obstruction.polynomial n H.coeff = H := F167.on_sites h.1
  exact order_lt_length (Nat.zero_le _ |>.trans_lt h.1) h.2
    (Symmetry.divisibility.mpr (by rwa [hpoly]))

theorem possible_orders :
    ∀ᶠ n : ℕ in atTop, ∀ (k : ℕ) (H : ℤ[X]), 0 < k → Littlewood n H →
      (X-1)^k ∣ H → InWindow 4 n k := by
  filter_upwards [screen_window] with n hn
  intro k H hk h ho
  exact hn k (h.screen hk (h.strict ho) ho)

end
end XII
