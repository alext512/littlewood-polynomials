import XII.Forcing

/-! Finiteness and quadratic degree before any positive size guard. -/
namespace XII
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

variable {n k d P Q : ℕ}

theorem raw_log (hk : 0 < k) (hn : k < n) (hd : IsPrimePow d)
    {j : ℕ} (hj : 0 < j) (hb : j ≤ b n k d) :
    (j:ℝ) * Real.log (n / (j:ℝ)) * d.totient < k * Real.log d.minFac := by
  have hn' := hk.trans hn
  have he := Real.log_lt_log (charge_pos hn' _) (below_b hn.le hj hb)
  have ht := Nat.totient_pos.mpr hd.pos
  rw [Real.log_exp,charge_log hn',score,lt_div_iff₀ (by positivity)] at he
  rw [Real.log_div (by positivity) (by positivity),mul_sub]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (sub_le_sub_left (factorial_log le_rfl) _) (by positivity)) he

/-- Bounding the factorial test at half its last successful index avoids a
size guard for the quadratic degree assertion. -/
theorem raw_degree (hk : 0 < k) (hn : k < n) (hd : IsPrimePow d) :
    b n k d * d.totient ≤ 24*k := by
  rcases Nat.eq_zero_or_pos (b n k d) with e|e
  · simp [e]
  have hcut := force_cutoff hk hn hd e
  by_cases hb : b n k d < 2
  · rw [show b n k d = 1 by omega,one_mul]
    have := Nat.totient_le d
    omega
  let j := b n k d / 2
  have hj : 0 < j := by unfold j; omega
  have hbj : 2*j ≤ b n k d := by unfold j; omega
  have he := raw_log hk hn hd hj (by omega)
  have hj' : 0 < (j:ℝ) := by exact_mod_cast hj
  have hn' := hk.trans hn
  have ht : 2 ≤ n / (j:ℝ) := (le_div_iff₀ hj').mpr (by
    exact_mod_cast hbj.trans ((b_le n k d).trans hn.le))
  have hl := Real.log_le_log (by norm_num : (0:ℝ) < 2) ht
  have hh : 1/2 ≤ Real.log (n/(j:ℝ)) := by linarith [Real.log_two_gt_d9]
  have hp : (0:ℝ) < d.minFac := by exact_mod_cast Nat.minFac_pos d
  have hu : (d.minFac:ℝ) ≤ 2*d.totient :=
    by exact_mod_cast (Nat.minFac_le hd.pos).trans (twice_totient hd)
  have hs := Real.sqrt_pos.mpr hp
  have hlog : Real.log d.minFac ≤ 2*Real.sqrt d.minFac := by
    linarith [Real.log_sqrt hp.le,Real.log_le_self hs.le]
  have hrt : Real.sqrt d.minFac ≤ 8*(n/(j:ℝ)) := by
    rw [← mul_div_assoc,le_div_iff₀ hj']
    apply le_of_mul_le_mul_right _ hs
    rw [mul_right_comm,← sq (Real.sqrt d.minFac),Real.sq_sqrt hp.le]
    have hkn : (k:ℝ) ≤ n := by exact_mod_cast hn.le
    linarith [mul_le_mul_of_nonneg_left hu hj'.le,
      mul_le_mul_of_nonneg_left hh (show 0 ≤ (j:ℝ)*d.totient by positivity),
      mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α:=ℝ) k),
      mul_le_mul_of_nonneg_right hkn hs.le]
  have hv : Real.log d.minFac ≤ 8*Real.log (n/(j:ℝ)) := by
    have hu' := Real.log_le_log hs hrt
    rw [Real.log_sqrt hp.le,Real.log_mul (by norm_num) (by positivity),
      show (8:ℝ)=2^3 by norm_num,Real.log_pow,Nat.cast_ofNat] at hu'
    linarith
  have hdg : (j:ℝ)*d.totient ≤ 8*k := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < Real.log (n/(j:ℝ)) by linarith)
    linarith [mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α:=ℝ) k)]
  have he' : j*d.totient ≤ 8*k := by exact_mod_cast hdg
  have hc : b n k d ≤ 3*j := by unfold j; omega
  refine (Nat.mul_le_mul_right _ hc).trans ?_
  rw [mul_assoc]
  omega

theorem raw_part (hk : 0 < k) (hn : k < n) (hp : Pair P Q)
    (hu : level k ≤ mix n k P Q) : P ≤ 4*k := by
  rcases Nat.eq_zero_or_pos (b n k P) with e|e
  · have he : level k ≤ score k P := by
      rw [mix,e,Nat.cast_zero,zero_mul,zero_add] at hu
      rw [score_eq]
      exact hu.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast b_le n k Q)
        (rate_pos hp.left).le)
    exact (cutoff_power hk hp.left he).trans (by omega)
  exact force_cutoff hk hn hp.left e

theorem raw_rate (hk : 0 < k) (hd : IsPrimePow d) (hu : d ≤ 4*k) :
    Real.log d.minFac ≤ 2*level k := by
  have he : (d.minFac:ℝ) ≤ (2*(k:ℝ))^2 := by
    exact_mod_cast (Nat.minFac_le hd.pos).trans (hu.trans (by nlinarith : 4*k ≤ (2*k)^2))
  have hl := Real.log_le_log (by exact_mod_cast Nat.minFac_pos d) he
  rw [Real.log_pow,Nat.cast_ofNat] at hl
  exact hl

theorem raw_mixed (hk : 0 < k) (hn : k < n) (hp : Pair P Q)
    (hu : level k ≤ mix n k P Q) : P*Q ≤ 384*k := by
  have ha := raw_part hk hn hp hu
  have hb := raw_part hk hn hp.swap (hu.trans_eq (mix_comm _ _ _ _))
  have hl := raw_rate hk hp.left ha
  have hr := raw_rate hk hp.right hb
  have hP : (0:ℝ) < P.totient := by exact_mod_cast Nat.totient_pos.mpr hp.left.pos
  have hQ : (0:ℝ) < Q.totient := by exact_mod_cast Nat.totient_pos.mpr hp.right.pos
  have hh : mix n k P Q * ((P.totient:ℝ)*Q.totient) =
      (b n k P:ℝ)*P.totient * Real.log Q.minFac +
      (b n k Q:ℝ)*Q.totient * Real.log P.minFac := by
    unfold mix rate
    field_simp
    ring
  have huv := mul_le_mul_of_nonneg_right hu (mul_pos hP hQ).le
  rw [hh] at huv
  have hx : (b n k P:ℝ)*P.totient ≤ 24*k := by exact_mod_cast raw_degree hk hn hp.left
  have hy : (b n k Q:ℝ)*Q.totient ≤ 24*k := by exact_mod_cast raw_degree hk hn hp.right
  have hm : (P.totient:ℝ)*Q.totient ≤ 96*k := by
    apply le_of_mul_le_mul_left _ (level_pos hk)
    linarith [mul_le_mul hx hr (Real.log_natCast_nonneg _) (by positivity),
      mul_le_mul hy hl (Real.log_natCast_nonneg _) (by positivity)]
  have he : (P*Q).totient ≤ 96*k := by
    rw [Nat.totient_mul hp.coprime]
    exact_mod_cast hm
  have := hp.totient_le
  omega

theorem raw_list (hk : 0 < k) (hn : k < n) (d : ℕ) (hu : 0 < raised n k d) :
    d ≤ 384*k ∧ raised n k d * d.totient ≤ 384*k := by
  rcases list_cases hu with rfl|⟨hd,hc⟩|⟨P,Q,hp,rfl,hm⟩
  · rw [raised_one,Nat.totient_one,mul_one]
    omega
  · have := cutoff_power hk hd hc
    have := cutoff_totient hk hd hc
    refine ⟨by omega,?_⟩
    rw [raised_pp hd,pureCount,if_pos hc]
    split_ifs
    · rw [one_mul]; omega
    rw [add_mul]
    have := raw_degree hk hn hd
    omega
  have he := raw_mixed hk hn hp hm
  rw [raised_of_ne hp.ne,hp.copies_eq,if_pos hm,one_mul]
  exact ⟨he,(Nat.totient_le _).trans he⟩

theorem raw_cover (hk : 0 < k) (hn : k < n) :
    F167.Supported (copies n k) (384*k) := by
  intro d hd
  exact Nat.eq_zero_of_not_pos fun h => (not_le_of_gt hd)
    (raw_list hk hn d (h.trans_le (copies_le_raised _ _ _))).1

theorem raw_monic (hk : 0 < k) (hn : k < n) : (modulus n k).Monic := by
  rw [modulus,(raw_cover hk hn).finite_product]
  exact layers_monic _ _

theorem raw_bound (hk : 0 < k) (hn : k < n) :
    (modulus n k).natDegree ≤ (384*k)^2 := by
  rw [modulus,(raw_cover hk hn).finite_product,layer_degree]
  have hu (d : ℕ) (_ : d ∈ Icc 1 (384*k)) : copies n k d * d.totient ≤ 384*k := by
    rcases Nat.eq_zero_or_pos (copies n k d) with e|e
    · simp [e]
    have hd := copies_le_raised n k d
    exact (Nat.mul_le_mul_right _ hd).trans (raw_list hk hn d (e.trans_le hd)).2
  refine (sum_le_card_nsmul _ _ _ hu).trans ?_
  rw [Nat.card_Icc,add_tsub_cancel_right,smul_eq_mul,sq]

theorem raw_root (hk : 0 < k) (hn : k < n) {z : ℂ}
    (hz : ((modulus n k).map toC).IsRoot z) :
    ∃ d ∈ Icc 1 (384*k), 0 < copies n k d ∧ IsPrimitiveRoot z d := by
  rw [modulus,(raw_cover hk hn).finite_product,layers,Polynomial.map_prod,IsRoot.def,eval_prod] at hz
  obtain ⟨d,hd,he⟩ := prod_eq_zero_iff.mp hz
  have hp := (mem_Icc.mp hd).1
  letI : NeZero (d:ℂ) := ⟨by exact_mod_cast (Nat.ne_of_gt hp)⟩
  rw [Polynomial.map_pow,map_cyclotomic,eval_pow] at he
  refine ⟨d,hd,Nat.pos_of_ne_zero (fun e => by simp [e] at he),isRoot_cyclotomic_iff.mp ?_⟩
  exact Classical.byContradiction fun hn => pow_ne_zero _ hn he

theorem order_one (h : Range n 1) (d : ℕ) :
    copies n 1 d = if d = 1 ∨ d = 2 then 1 else 0 := by
  by_cases e : d = 1
  · simp [e]
  have hb (i : ℕ) (hi : IsPrimePow i) : b n 1 i = 0 := by have := h.b_lt hi; omega
  by_cases hd : IsPrimePow d
  · rw [copies_pp hd,pureCount,hb d hd,if_pos rfl]
    have he : level 1 ≤ score 1 d ↔ d = 2 := by
      refine ⟨fun hs => by have := cutoff_power (by decide : 0 < 1) hd hs
                           have := hd.one_lt
                           omega,?_⟩
      intro he
      subst d
      rw [pure_integer (by decide) hd]
      decide
    simp [he,e]
  have hh : ¬Mixed n 1 d := by
    rintro ⟨P,Q,hp,_,hu⟩
    rw [mix,hb P hp.left,hb Q hp.right,Nat.cast_zero,zero_mul,zero_mul,zero_add] at hu
    exact (not_le_of_gt (level_pos h.pos)) hu
  have h2 : d ≠ 2 := by
    rintro rfl
    exact hd Nat.prime_two.isPrimePow
  simp [copies,e,hd,hh,h2]

end
end XII
