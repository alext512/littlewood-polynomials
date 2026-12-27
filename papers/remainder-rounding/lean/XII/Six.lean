import XII.Window

/-! Both immediate contributions at a fixed mixed order on the scale of A §4. -/
namespace XII
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

variable {n k P Q : ℕ} {a A C M : ℝ}

theorem Range.depth_b (h : Range n k) (hp : IsPrimePow P) :
    depth n k P ≤ b n k P + 1 := by
  rw [depth,div_le_iff₀ h.log_pos]
  exact (h.maximal hp).trans (sub_le_self _ (Real.log_nonneg
    (by exact_mod_cast Nat.factorial_pos (b n k P+1))))

theorem Mild.level_log (h : Mild n k A) :
    level k ≤ 2*Real.log (Real.log n) := by
  have ha := h.cheb.pos
  have hh : 2*ratioK n k ≤ Real.log n :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith : 2 ≤ 100+8*A) h.ratio_pos.le) h.small
  rw [ratioK,← mul_div_assoc,div_le_iff₀ h.log_pos,← sq] at hh
  have hp := h.pos
  have he := Real.log_le_log (by positivity) hh
  rwa [Real.log_pow,Nat.cast_ofNat] at he

theorem immediate (hp : IsPrimePow P) (hq : IsPrimePow Q) (ha : 0 < a) (hc : 0 < C)
    (hm : 1 ≤ M) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 0 < k → InWindow C n k →
    a*(Real.log n)^2 ≤ k*Real.log (Real.log n) →
    M*level k ≤ b n k P * rate Q := by
  obtain ⟨A,hA⟩ := cheb_exists
  have hp' := rate_pos hp
  have hq' := rate_pos hq
  have hm' : 0 < M := by linarith
  let L := (2*M/rate Q+1) / (a * rate P)
  filter_upwards [uniform_window hc hA,logN_top.eventually (log_power_small L 2),
    logN_top.eventually (Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1))]
    with n hn hu hv
  intro k hk hw hl
  have h := (hn k hk hw).1
  have hh := h.log_pos
  have hv' : 0 < Real.log (Real.log n) := zero_lt_one.trans_le hv
  have hb : (2*M/rate Q+1)*Real.log (Real.log n) ≤ depth n k P := by
    rw [depth,score_eq,le_div_iff₀ hh]
    apply le_of_mul_le_mul_right _ hv'
    unfold L at hu
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at hu
    calc _
        = ((2*M/rate Q+1)*Real.log (Real.log n)^2)*Real.log n := by ring
      _ ≤ Real.log n*(a*rate P)*Real.log n := mul_le_mul_of_nonneg_right hu hh.le
      _ = a*(Real.log n)^2 * rate P := by ring
      _ ≤ k*Real.log (Real.log n)*rate P := mul_le_mul_of_nonneg_right hl hp'.le
      _ = _ := by ring
  have he := hb.trans (h.depth_b hp)
  rw [add_mul,one_mul,div_mul_eq_mul_div] at he
  refine le_trans (mul_le_mul_of_nonneg_left h.level_log hm'.le) ?_
  rw [← mul_assoc,mul_comm M,← div_le_iff₀ hq']
  linarith only [he,hv]

theorem Pair.active (hp : Pair P Q) (h : level k ≤ mix n k P Q) :
    copies n k (P*Q) = 1 := by
  have he : P*Q ≠ 1 :=
    ne_of_gt (one_lt_mul_of_lt_of_le hp.left.one_lt hp.right.one_lt.le)
  exact if_neg he |>.trans ((if_neg hp.not_pp).trans (if_pos ⟨P,Q,hp,rfl,h⟩))

theorem pair_six : Pair 2 3 :=
  ⟨Nat.prime_two.isPrimePow,Nat.prime_three.isPrimePow,by decide⟩

theorem six (ha : 0 < a) (hc : 0 < C) (hm : 1 ≤ M) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 0 < k → InWindow C n k →
    a*(Real.log n)^2 ≤ k*Real.log (Real.log n) →
    M*level k ≤ b n k 2 * Real.log 3 / 2 ∧
    M*level k ≤ b n k 3 * Real.log 2 ∧ copies n k 6 = 1 := by
  filter_upwards [immediate pair_six.left pair_six.right ha hc hm,
    immediate pair_six.right pair_six.left ha hc hm] with n hl hr
  intro k hk hw hu
  have h1 := hl k hk hw hu
  have h2 := hr k hk hw hu
  have he : rate 3 = Real.log 3/2 := by
    rw [rate,Nat.prime_three.minFac_eq,Nat.totient_prime Nat.prime_three]
    norm_num
  have hf : rate 2 = Real.log 2 := by
    rw [rate,Nat.prime_two.minFac_eq,Nat.totient_prime Nat.prime_two]
    norm_num
  refine ⟨by rwa [he,← mul_div_assoc] at h1, by rwa [hf] at h2, pair_six.active ?_⟩
  rw [mix]
  have hm' := le_mul_of_one_le_left (level_pos hk).le hm
  linarith [level_pos hk]

end
end XII
