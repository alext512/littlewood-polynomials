import Arithmetic.FinitePeriod
import Arithmetic.Suborder
import Arithmetic.EndpointLoss

/-! The auxiliary list in §17 is downward closed. Its period uses
the odd part of the lcm with the indicated least binary factor. -/
namespace Arithmetic
open Filter Finset Polynomial
open scoped Topology Classical
noncomputable section

variable {m k h n d e : ℕ} {a x θ : ℝ} {M K : ℕ → ℕ} {r : Bool}

theorem short_closed (hm : 2 ≤ m) (hk : 0 < k) (hd : d ∈ short m k a)
    (he : e ∣ d) (he' : e ≠ 1) : e ∈ short m k a := by
  by_cases hh : e = d
  · exact hh.symm ▸ hd
  obtain ⟨hd,h⟩ := mem_short.mp hd
  have hm0 : 0 < m := by omega
  obtain ⟨hf,hs,_⟩ := Grid.suborder hm0 hk (eps_pos hm) hd he he' hh
  refine mem_short.mpr ⟨hf,?_⟩
  rcases h with hl|hr
  · left
    obtain ⟨p,i,hp,rfl⟩ := power_cases (powers_primePow hd)
    obtain ⟨j,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp he
    cases j with
    | zero => simp at he'
    | succ j =>
      rw [minFac_pow_succ hp]
      rwa [minFac_pow_succ hp] at hl
  exact Or.inr (hr.trans (div_le_div_of_nonneg_right hs.le (scale_pos hm0).le))

theorem short_period (hm : Room m) (hk0 : 0 < k) (hk : k ≤ cap m)
    (ha : eps m ≤ a) (ha' : a ≤ 1) :
    let s := short m k a
    s.lcm id ∣ stride m k a ∧
    stride m k a = spacing (s.filter fun d => ¬2 ∣ d) * 2^binaryPower m k s ∧
    IsLeast {i : ℕ | (pad m k s).natDegree < 2 ^ i} (binaryPower m k s) := by
  have hs := short_roster hm hk0 hk ha ha'
  exact ⟨hs.lcm_period,period_shape (fun _ hd => hs.primePow hd) hs.degree_pos⟩

theorem Regime.forty_four (h : Regime M K x) (ha : 0 < a) (ha' : a < 1) :
    Tendsto (fun i => Real.log (stride (M i) (K i) a) / scale (M i)) atTop (𝓝 (x/a)) ∧
    Tendsto (fun i => Real.log ((short (M i) (K i) a).lcm id : ℕ) / scale (M i)) atTop (𝓝 (x/a)) := by
  refine ⟨h.stride_limit tendsto_const_nhds ha ha', h.lcm_limit
    (Eventually.of_forall fun _ => short_sub _ _ _) ?_⟩
  simp only [short_heavy]
  exact h.above_limit tendsto_const_nhds ha

theorem forty_six (ha : 0 < a) (ha' : a < 1) (hθ : 0 < θ) :
    ∀ᶠ m : ℕ in atTop, ∀ n k h r, InBlock m n → InBlock m (n+2*h) →
      stride m k a ∣ h → sizeAt m θ ≤ h → ∀ G, Success m n k r (eps m) 1 G →
      Feasible (n+2*h) r (orderPoly m k) (listPoly (short m k a))
        (X^h*G) (1-marginGain m (n+2*h) h) := by
  filter_upwards [room_eventually, eps_zero.eventually_lt_const ha,
    poly_le_block_pow 200 hθ] with m hm he hp
  intro n k h r hn hN hd hh G hG
  have hh' : scale m^200 ≤ h := by
    rw [sizeAt_eq] at hh
    exact (pow_le_pow_left₀ (Real.log_natCast_nonneg _) (scale_le m) 200).trans (hp.trans hh)
  have hs := short_roster hm hG.1 hG.2.1 he.le ha'.le
  exact hs.thirty_five hn hN hd hh' (hG.2.2.restrict (short_sub _ _ _))

theorem Regime.small_bases (h : Regime M K x) :
    Tendsto (fun i => Real.log
      (((full (M i) (K i)).filter (fun d => ¬ Large (M i) d.minFac)).lcm id : ℕ) /
        scale (M i)) atTop (𝓝 0) := by
  apply h.lcm_limit (Eventually.of_forall fun _ => filter_subset _ _)
  have he (m k : ℕ) : heavy m ((full m k).filter (fun d => ¬ Large m d.minFac)) = ∅ := by
    ext d
    simp [mem_heavy]
  simp only [he,mass,sum_empty,zero_div]
  exact tendsto_const_nhds

end
end Arithmetic
