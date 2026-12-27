import Arithmetic.Scale
import Arithmetic.PrimeMass
import PrimeNumberTheoremAnd.Wiener

/-! A direct order cap. All prime powers below 7m/8 whose prime base
is at least √m must divide any hypothetical high-order length in this block.
The remaining prime powers have total von Mangoldt weight o(m). -/
namespace Arithmetic
open Finset Filter
open scoped Topology
noncomputable section

variable {m n d k : ℕ} {a c : ℝ} {r : Bool}

theorem mass_limit : Tendsto (fun n : ℕ => mass (range n) / (n:ℝ)) atTop (𝓝 1) :=
  WeakPNT

theorem mass_lower :
    ∀ᶠ n : ℕ in atTop, 19 / 20 * (n:ℝ) ≤ mass (range n) := by
  filter_upwards [mass_limit.eventually (lt_mem_nhds (show (19:ℝ)/20 < 1 by norm_num)),
    eventually_gt_atTop 0] with n hn hn0
  exact ((lt_div_iff₀ (by exact_mod_cast hn0 : (0:ℝ) < n)).mp hn).le

theorem score_above_cap (hm : 16 ≤ m) (hk : cap m ≤ k)
    (hd : d < m*7/8) (hp : ⌈Real.sqrt m⌉₊ ≤ d.minFac) (hq : IsPrimePow d) :
    Real.log (2 * (block m : ℝ)) < score k d := by
  have hm' : (16:ℝ) ≤ m := by exact_mod_cast hm
  have hpos : (0:ℝ) < m := by linarith
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have he : 2 * (m:ℝ)^2 ≤ k * (ell m:ℝ) := by
    refine (cap_lower (by omega : 2 ≤ m)).trans ?_
    gcongr
  have hmfac : Real.sqrt m ≤ d.minFac := (Nat.le_ceil _).trans (by exact_mod_cast hp)
  have hlg := Real.log_le_log (Real.sqrt_pos.mpr hpos) hmfac
  rw [Real.log_sqrt hpos.le] at hlg
  have hbig : (m:ℝ)^2 * Real.log 2 ≤ k * Real.log d.minFac := by
    have h1 := mul_le_mul_of_nonneg_right he hl.le
    have h2 := mul_le_mul_of_nonneg_left (ell_upper (by omega : 0 < m)) (Nat.cast_nonneg k (α := ℝ))
    have h3 := mul_le_mul_of_nonneg_left hlg (Nat.cast_nonneg k (α := ℝ))
    linarith
  have ht : 8 * (d.totient:ℝ) ≤ 7 * m := by
    exact_mod_cast (show 8 * d.totient ≤ 7 * m by have := Nat.totient_le d; omega)
  have hu : ((m:ℝ)+1) * d.totient < (m:ℝ)^2 := by
    nlinarith [mul_le_mul_of_nonneg_left ht hpos.le]
  rw [log_upper_edge,score,lt_div_iff₀ (by exact_mod_cast Nat.totient_pos.mpr hq.pos : (0:ℝ) < d.totient)]
  rw [mul_right_comm]
  exact (mul_lt_mul_of_pos_right hu hl).trans_le hbig

theorem high_cap_divides (hm : 16 ≤ m) (hn : InBlock m n) (hk : cap m ≤ k)
    (hdiv : ∀ d : ℕ, IsPrimePow d → ¬ 2 ∣ d →
      Real.log (2 * (block m : ℝ)) < score k d → d ∣ n) :
    mass (range (m*7/8)) ≤ (⌈Real.sqrt m⌉₊ : ℝ) * Real.log m + ((m:ℝ)+1) * Real.log 2 := by
  rw [mass_split _ ⌈Real.sqrt m⌉₊]
  apply add_le_add
  · exact mass_small_le (by omega : 0 < m) (fun d hd => by have := mem_range.mp hd; omega) _
  · refine (mass_le_log hn.pos ?_).trans ?_
    · intro d hd hq
      obtain ⟨hd,hp⟩ := mem_filter.mp hd
      apply hdiv d hq _ (score_above_cap hm hk (mem_range.mp hd) hp hq)
      intro he
      have h' : (4:ℝ) ≤ Real.sqrt m := by
        apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
        norm_num
        exact_mod_cast hm
      have hc : 4 ≤ ⌈Real.sqrt m⌉₊ := by exact_mod_cast h'.trans (Nat.le_ceil _)
      have := Nat.minFac_le_of_dvd (by decide : 2 ≤ 2) he
      omega
    · rw [← log_upper_edge]
      exact Real.log_le_log (by exact_mod_cast hn.pos) (by exact_mod_cast hn.2.le)

theorem no_high_cap :
    ∀ᶠ m : ℕ in atTop, ∀ n k, InBlock m n →
      (∀ d : ℕ, IsPrimePow d → ¬2 ∣ d →
       Real.log (2 * (block m : ℝ)) < score k d → d ∣ n) → k < cap m := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 mass_lower
  filter_upwards [eventually_ge_atTop (8*N+100),eventually_log_sqrt
    (by norm_num : (0:ℝ) < 1/100)] with m hm hlog
  intro n k hn hdiv
  by_contra! hk
  have hu := high_cap_divides (by omega : 16 ≤ m) hn hk hdiv
  have hm' : (100:ℝ) ≤ m := by exact_mod_cast (show 100 ≤ m by omega)
  have hs : (1:ℝ) ≤ Real.sqrt m :=
    (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
  have he : (⌈Real.sqrt m⌉₊ : ℝ) ≤ 2 * Real.sqrt m :=
    (Nat.ceil_lt_add_one (Real.sqrt_nonneg _)).le.trans (by linarith)
  have hsmall : (⌈Real.sqrt m⌉₊ : ℝ) * Real.log m ≤ (m : ℝ) / 50 := by
    have h := mul_le_mul he hlog (Real.log_nonneg (by linarith)) (by positivity)
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ m by positivity)]
  have he' : ((m:ℝ)+1) * Real.log 2 ≤ ((m:ℝ)+1) * (7/10) :=
    mul_le_mul_of_nonneg_left (by linarith [Real.log_two_lt_d9]) (by positivity)
  have hs' : 7 * (m:ℝ) ≤ 8 * ((↑(m*7/8 : ℕ) : ℝ) + 1) :=
    by exact_mod_cast (show 7*m ≤ 8 * (m*7/8 + 1) by omega)
  have hw := hN (m*7/8) (by omega)
  linarith

theorem orders_below_cap :
    ∀ᶠ m : ℕ in atTop, ∀ n k r, InBlock m n → 0 < k → AtLeast n k r → k < cap m := by
  filter_upwards [no_high_cap,eventually_gt_atTop 0] with m h hm
  exact fun n k r hn hk hw => h n k hn fun _ => AtLeast.required_divisor hm hn hk hw

theorem outer_below_cap :
    ∀ᶠ m : ℕ in atTop, ∀ n k r a c, InBlock m n → Box m n k r a c → k < cap m := by
  filter_upwards [no_high_cap,eventually_gt_atTop 0] with m h hm
  exact fun n k r a c hn hw => h n k hn fun _ => Box.required_divisor hm hn hw

/-- Uniform outer necessity, including rejection above the order cap. -/
theorem necessity :
    ∀ᶠ m : ℕ in atTop, ∀ n k r, InBlock m n → 0 < k → AtLeast n k r →
      ∀ a : ℝ, Box m n k r a 1 := by
  filter_upwards [orders_below_cap,eventually_gt_atTop 0] with m h hm
  exact fun n k r hn hk hw => finite_necessity hm hn hk (h n k r hn hk hw).le hw

theorem full_necessity :
    ∀ᶠ m : ℕ in atTop, ∀ n k r, InBlock m n → 0 < k → AtLeast n k r → Outer m n k r := by
  filter_upwards [necessity] with m h
  exact fun n k r hn hk hw => h n k r hn hk hw (eps m)

end
end Arithmetic
