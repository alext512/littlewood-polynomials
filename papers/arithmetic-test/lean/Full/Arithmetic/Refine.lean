import Arithmetic.Average

/-! Reduction and extension of the integer classes at a different
threshold. This proves the claimed implication before any sign counting. -/
namespace Arithmetic
open Finset Filter Polynomial
noncomputable section

variable {m n k : ℕ} {a c : ℝ} {r : Bool} {P V H G Q T : ℤ[X]} {s : Finset ℕ}
variable {w : ℕ → ℝ}

theorem Lift.admissible (hn : 0 < n) (hp : P.Monic)
    (hr : P.reverse = C ((-1:ℤ)^k) * P) (hs : ∀ i ∈ s, 0 < i)
    (h : Lift n k r P V G H) (he : H = P*Q) : Admissible n r P (listPoly s) Q := by
  refine ⟨⟨Q.map modTwo,?_,by rw [sub_self]; exact dvd_zero _⟩,?_⟩
  · rw [← Polynomial.map_mul,← he,h.2.1]
  · have hH : H ≠ 0 := by
      intro hz
      have hh := h.2.1
      rw [hz,Polynomial.map_zero] at hh
      exact (ones_exact (ZMod 2) hn).1 hh.symm
    have hg := h.1
    rw [he] at hH hg
    rw [natDegree_mul hp.ne_zero (right_ne_zero_of_mul hH)] at hg
    have hq : Q.natDegree ≤ n-1-P.natDegree := by omega
    intro hy
    have ht := h.2.2.2 hy
    rw [he,turn_mul hr (by omega) hq] at ht
    have hu := mul_left_cancel₀ hp.ne_zero ht
    apply (classMirror_iff hs).mpr
    intro d hd z hz
    exact (congrArg (aeval z) hu).symm.trans (eval_reflect (hz.ne_zero (hs d hd).ne') hq)

theorem Prepared.refine_class {δ : ℝ} (hn : 0 < n) (hp : P.Monic)
    (hr : P.reverse = C ((-1:ℤ)^k) * P) (hs : ∀ i ∈ s, 0 < i)
    (ht : P * listPoly s ∣ T) (hc : 1-δ ≤ c) (h : Prepared n k r P V G T H w δ) :
    ∃ Q, V ∣ Q-G ∧ Feasible n r P (listPoly s) Q c := by
  obtain ⟨Q,hQ⟩ := h.lift.dvd
  refine ⟨Q,?_,h.lift.admissible hn hp hr hs hQ,w,
    fun i hi => (h.small i hi).trans hc,?_⟩
  · have he := h.lift.2.2.1
    rwa [hQ,← mul_sub,mul_dvd_mul_iff_left hp.ne_zero] at he
  · rw [Realizes,← hQ]
    exact (Polynomial.map_dvd toReal ht).trans h.matched

theorem margin_coarse (hm : Room m) (ha : 1/8 ≤ a) :
    margin m (eps m) ≤ delta m a / 2 := by
  have he := hm.1
  have hscale : 32 ≤ scale m := by
    have he' : (64:ℝ) ≤ m := by exact_mod_cast he
    linarith [scale_half m]
  have ht : eps m * scale m + 2 ≤ a * scale m := by
    have he' : eps m + 1/16 ≤ a := by linarith [eps_le (by omega : 2 ≤ m)]
    nlinarith [mul_le_mul_of_nonneg_right he' (by linarith : 0 ≤ scale m)]
  refine (margin_lt m (eps m)).le.trans ?_
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2),show 2 * delta m (eps m) * 2 =
    4 * delta m (eps m) by ring]
  apply le_of_mul_le_mul_left _ (by exact_mod_cast block_pos m : (0:ℝ) < block m)
  rw [mul_left_comm,delta_exp,delta_exp,← Real.log_le_log_iff (by positivity) (Real.exp_pos _),
    Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp,Real.log_exp,
    show (4:ℝ) = 2^2 by norm_num,Real.log_pow]
  push_cast
  linarith [Real.log_two_lt_d9]

theorem Success.extend (hm : Space m) (hn : InBlock m n) (ha : Allowed m a) (hc : 1/8 ≤ a)
    (h : Success m n k r a (1-margin m a) G) :
    ∃ Q, listPoly (retained m k a) ∣ Q-G ∧
      Success m n k r (eps m) (1-margin m (eps m)) Q := by
  have h2 := hm.ge
  obtain ⟨H,w,hp⟩ := hm.prepared n k r hn a ha G h
  have hk : k ≤ 2*block m := (hm.room.order_le h.2.1).trans (by omega)
  have he : pad m k (retained m k (eps m)) ∣ strongPoly m k :=
    (pad_dvd m k (retained_sub_extra h2 le_rfl)).trans (table_dvd _ _)
  obtain ⟨Q,hQ,hf⟩ := hp.refine_class hn.pos (order_monic (by omega) hk)
    (reverse_order (by omega) hk) (fun i hi => (powers_primePow hi).pos)
    he (sub_le_sub_left (margin_coarse hm.room hc) 1)
  exact ⟨Q,hQ,h.1,h.2.1,hf⟩

theorem coarse_inner :
    ∀ᶠ m : ℕ in atTop, ∀ n k r a, InBlock m n → Allowed m a → 1/8 ≤ a →
      Box m n k r a (1-margin m a) → Inner m n k r := by
  filter_upwards [space_eventually] with m hm
  rintro n k r a hn ha hc ⟨G,hG⟩
  obtain ⟨Q,_,hQ⟩ := hG.extend hm hn ha hc
  exact ⟨Q,hQ⟩

end
end Arithmetic
