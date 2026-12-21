import Arithmetic.OrdinaryPeriod
import Arithmetic.Refine

/-! Uniform extra-interval estimates at the original threshold.
The margin is the rounded, rational one rather than the real lower bound. -/
namespace Arithmetic
open Filter Finset
open scoped Topology Classical
noncomputable section

variable {m k h n : ℕ} {a : ℝ} {r : Bool}

theorem sizeAt_eps (m : ℕ) : sizeAt m (eps m) = Real.exp (width m) := rfl

theorem sizeAt_delta (m : ℕ) (a : ℝ) :
    sizeAt m (a+eps m) = block m * delta m a := by
  rw [sizeAt,add_mul,delta_exp,width]

theorem interval_width :
    ∀ᶠ m : ℕ in atTop, 4*(m:ℝ)^100 ≤ sizeAt m (eps m) := by
  filter_upwards [poly_le_width 101 (by norm_num : (0:ℝ) < 1),eventually_ge_atTop 4] with m he hm
  rw [sizeAt_eps]
  rw [one_mul,show 101 = 100+1 from rfl,pow_succ'] at he
  exact le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hm : (4:ℝ) ≤ m)
    (by positivity)) he

theorem interval_margin (hm : 0 < m) (hw : 4*(m:ℝ)^100 ≤ sizeAt m (eps m))
    (hn : InBlock m n) (ha : eps m ≤ a) (hh : sizeAt m (a+2*eps m) ≤ h) :
    m^100 ≤ h ∧ margin m a ≤ loss m n h := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have he : 0 ≤ eps m := by unfold eps; positivity
  have hl := sizeAt_mono m (show eps m ≤ a+2*eps m by linarith)
  have hc : (m:ℝ)^80 ≤ (m:ℝ)^100 := pow_le_pow_right₀ hm' (by norm_num)
  have hn' := hn.pos
  have hn2 : (n:ℝ) ≤ 2*(block m:ℝ) := by exact_mod_cast hn.2.le
  constructor
  · have hh' : (m:ℝ)^100 ≤ h := by
      linarith only [hw,hl,hh,pow_nonneg (Nat.cast_nonneg (α := ℝ) m) 100]
    exact_mod_cast hh'
  · rw [loss,le_div_iff₀ (by positivity)]
    calc
      _ ≤ 2 * delta m a * (2*(block m:ℝ) * (m:ℝ)^80) :=
        mul_le_mul (margin_lt m a).le (mul_le_mul_of_nonneg_right hn2 (by positivity))
          (by positivity) (by have := delta_pos m a; positivity)
      _ = ((block m:ℝ)*delta m a) * (4*(m:ℝ)^80) := by ring
      _ ≤ ((block m:ℝ)*delta m a) * sizeAt m (eps m) := by
        exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (Nat.cast_nonneg _) (delta_pos _ _).le)
      _ = sizeAt m (a+2*eps m) := by
        rw [← sizeAt_delta,← sizeAt_add,two_mul,add_assoc]
      _ ≤ _ := hh

theorem Box.interval (ho : Box m n k r a 1) (hm : Room m)
    (hw : 4*(m:ℝ)^100 ≤ sizeAt m (eps m))
    (hn : InBlock m n) (hN : InBlock m (n+2*h)) (ha : Allowed m a)
    (hd : ordinary m k a ∣ h) (hh : sizeAt m (a+2*eps m) ≤ h) :
    Box m (n+2*h) k r a (1-margin m a) := by
  have := hm.1
  obtain ⟨G,hk0,hk,hG⟩ := ho
  have hr := ordinary_roster hm hk0 hk ha.1 (ha.2.trans (by norm_num))
  obtain ⟨hl,he⟩ := interval_margin (by omega) hw hN ha.1 hh
  exact ⟨_,hk0,hk,(hr.interval hn hN hd hl hG).mono (sub_le_sub_left he 1)⟩

theorem ordinary_count :
    ∀ᶠ m : ℕ in atTop, ∀ (k : ℕ) (r : Bool) (a : ℝ), 1/8 ≤ a → a ≤ 7/8 →
      (mandatory m k:ℝ) * (gaps m k r).card ≤
        2*((ordinary m k a:ℝ) + sizeAt m (a+2*eps m)) := by
  filter_upwards [space_eventually,interval_width] with m hm hw
  intro k r a ha ha'
  have h2 := hm.ge
  have h0 : 0 < m := by omega
  have ha0 : Allowed m a := ⟨(eps_le h2).trans (by linarith),ha'⟩
  have hs : ∀ n ∈ gaps m k r, InBlock m n ∧ mandatory m k ∣ n := by
    intro n hn
    obtain ⟨hn,ho,_⟩ := mem_gaps.mp hn
    exact ⟨hn,ho.mandatory_dvd h2 hn⟩
  have hp : ∀ n ∈ gaps m k r, ∀ h : ℕ, ordinary m k a ∣ h →
      sizeAt m (a+2*eps m) ≤ h → n+2*h ∉ gaps m k r := by
    intro n hn h hd hh hN
    obtain ⟨hn,ho,_⟩ := mem_gaps.mp hn
    obtain ⟨hN,_,hi⟩ := mem_gaps.mp hN
    have hc := Box.coarsen h0 (eps_pos h2) ha0.1 ho
    obtain ⟨G,hG⟩ := hc.interval hm.room hw hn hN ha0 hd hh
    obtain ⟨H,_,hH⟩ := hG.extend hm hN ha0 ha
    exact hi ⟨H,hH⟩
  obtain ⟨hr,hu⟩ := count_rules (mandatory_pos h2 k) (ordinary_pos m k a)
    (mandatory_ordinary h2 k (by linarith) (by linarith)) (sizeAt_pos _ _).le hs hp
  exact hr.period_bound hu

end
end Arithmetic
