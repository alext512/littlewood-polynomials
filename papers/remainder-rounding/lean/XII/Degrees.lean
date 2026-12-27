import XII.Monotone
import F167.Dilation
import F167.Selection

/-! Uniform finite degree and span bounds, with the mixed orders counted once. -/
namespace XII
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

variable {n k t d P Q : ℕ}

theorem Range.b_degree (h : Range n k) (hd : IsPrimePow d) :
    b n k d * d.totient ≤ k := by
  by_cases hb : b n k d = 0
  · simp [hb]
  have hl := h.forced_listed (Nat.pos_of_ne_zero hb)
  have he := h.b_est hd
  have ht := Nat.totient_pos.mpr hd.pos
  have hu : Real.log d.minFac ≤ level k := Real.log_le_log (by exact_mod_cast Nat.minFac_pos d)
    (by exact_mod_cast cutoff_base h.pos hd hl)
  rw [score,← mul_div_assoc,lt_div_iff₀ (by positivity)] at he
  have hv : (b n k d:ℝ) * d.totient ≤ k := by
    apply le_of_mul_le_mul_right _ h.log_pos
    have hh : 2 * Real.log d.minFac ≤ Real.log n := by linarith [h.large,h.log_pos]
    linarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) k)]
  exact_mod_cast hv

theorem Range.pure_degree (h : Range n k) (hd : IsPrimePow d) :
    raised n k d * d.totient ≤ 3*k := by
  rcases Nat.eq_zero_or_pos (raised n k d) with e|e
  · simp [e]
  rw [raised_pp hd] at e
  have ht := cutoff_totient h.pos hd (pure_pos.mp e)
  rw [raised_of_ne hd.ne_one]
  refine (Nat.mul_le_mul_right _ (h.free hd).2).trans ?_
  rw [add_mul]
  have := h.b_degree hd
  omega

theorem Range.row_degree (h : Range n k) (d : ℕ) :
    raised n k d * d.totient ≤ 4*k := by
  rcases Nat.eq_zero_or_pos (raised n k d) with e|e
  · simp [e]
  rcases list_cases e with rfl|⟨hp,_⟩|⟨P,Q,hp,rfl,hu⟩
  · simp only [raised_one,Nat.totient_one,mul_one]
    have := h.pos
    omega
  · exact (h.pure_degree hp).trans (by omega)
  rw [raised_of_ne hp.ne,hp.copies_eq,if_pos hu,one_mul]
  exact (Nat.totient_le _).trans (h.mix_four hp hu)

theorem Range.row_size (h : Range n k) (d : ℕ) :
    raised n k d * d ≤ 6*k := by
  rcases Nat.eq_zero_or_pos (raised n k d) with e|e
  · simp [e]
  rcases list_cases e with rfl|⟨hp,_⟩|⟨P,Q,hp,rfl,hu⟩
  · rw [raised_one,mul_one]
    have := h.pos
    omega
  · refine (Nat.mul_le_mul_left _ (twice_totient hp)).trans ?_
    rw [mul_left_comm]
    have := h.pure_degree hp
    omega
  rw [raised_of_ne hp.ne,hp.copies_eq,if_pos hu,one_mul]
  exact (h.mix_four hp hu).trans (by omega)

theorem layer_degree (m : ℕ → ℕ) (D : ℕ) :
    (layers D m).natDegree = ∑ d ∈ Icc 1 D, m d * d.totient := by
  rw [layers,natDegree_prod_of_monic _ _ (fun d _ => (cyclotomic.monic d ℤ).pow _)]
  simp only [natDegree_pow,natDegree_cyclotomic]

theorem Range.rank_le (h : Range n k) :
    F167.rankB (raised n k) ≤ 16*k^2 := by
  rw [F167.rankB,h.support.finite_product,layer_degree]
  refine (sum_le_card_nsmul _ _ _ (fun i _ => h.row_degree i)).trans ?_
  rw [Nat.card_Icc,add_tsub_cancel_right,smul_eq_mul]
  exact le_of_eq (by ring)

theorem Range.rank_ge (h : Range n k) :
    k+1 ≤ F167.rankB (raised n k) := by
  have hh : 1 ∈ Icc 1 (4*k) := mem_Icc.mpr ⟨le_rfl,by have := h.pos; omega⟩
  rw [F167.rankB,h.support.finite_product,layer_degree]
  simpa only [raised_one,Nat.totient_one,mul_one] using single_le_sum
    (f:=fun i => raised n k i * i.totient) (fun _ _ => Nat.zero_le _) hh

theorem Range.rank_pos (h : Range n k) : 1 ≤ F167.rankB (raised n k) :=
  (Nat.succ_pos k).trans_le h.rank_ge

theorem Range.fits (h : Range n k) : F167.Fits (raised n k) (lengthD n k) :=
  (F167.firstD_spec ⟨_,h.support⟩ h.rank_pos).1

def others (k : ℕ) := (Icc 1 (4*k)).erase 1

theorem mem_others : d ∈ others k ↔ 1 < d ∧ d ≤ 4*k := by
  simp only [others,mem_erase,mem_Icc]
  omega

def spanCost (n k : ℕ) := ∑ d ∈ others k, copies n k d * (d-1)

theorem Range.span_le (h : Range n k) : spanCost n k ≤ 24*k^2 := by
  have hu (d : ℕ) (_ : d ∈ others k) : copies n k d * (d-1) ≤ 6*k :=
    (Nat.mul_le_mul (copies_le_raised n k d) (Nat.sub_le d 1)).trans (h.row_size d)
  refine (sum_le_card_nsmul _ _ _ hu).trans ?_
  have he : (others k).card ≤ 4*k := by
    simpa only [others,Nat.card_Icc,add_tsub_cancel_right] using card_le_card (erase_subset 1 (Icc 1 (4*k)))
  exact (Nat.mul_le_mul_right _ he).trans (le_of_eq (by ring))

end
end XII
