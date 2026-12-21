import Arithmetic.PairSchedule
import Arithmetic.ResidueProfile

/-! Read back all the weighted moments. The same schedule handles the
retained phases, the dropped divisors and the missing primes. -/
namespace Arithmetic.ContinuousTime
open Finset Legendre
noncomputable section

def pairCost (n J k : ℕ) (D : Finset ℕ) :=
  shiftCost k ((Residues.schedule D).sum*J) n

variable {n J i k q : ℕ} {D R : Finset ℕ} {F : Profile} {g : ℕ → ℕ → ℝ} {A : ℕ → ℝ}
  {ρ : ℝ} {z : ℂ}

theorem Plan.weighted (h : Plan n J D R F g A ρ) (hi : i ≤ k) (hw : ‖z‖ = 1) :
    ‖observed n (averaged n J D R F g) z i -
      Residues.evaluation Complex.ofRealHom
        (Residues.output J (Residues.schedule D) R g (slack J F)
          (Residues.modulate (pack n (read n J F)) (W n i))
          (Residues.modulate (pack n (read n J (spare F))) (W n i))) z/n‖ ≤ pairCost n J k D := by
  obtain ⟨hv,hl⟩ := slack_sup h.margin.le (pack_slack h.pos h.bounded h.margin.le h.radius n)
  exact output_cost (h.pos.trans_le h.fits) (pack_window _ _) (pack_window _ _) hv hl hi hw J
    h.ready.positive h.pr h.budget h.slack_pos

theorem Plan.retained (h : Plan n J D R F g A ρ) (hi : i ≤ k) (hz : z^J = 1) (hw : ‖z‖ = 1) :
    ‖observed n (averaged n J D R F g) z i - spectrum J F z i‖ ≤
      pairCost n J k D + J * quadCost k / n := by
  have he := h.weighted hi hw
  rw [Residues.retained_real Complex.ofRealHom h.ready h.sub h.cen h.pos (dvd_refl _) hz,
    pack_evaluation] at he
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add he (read_cost h.pos h.fits h.bound hi hz hw))

theorem Plan.removed (h : Plan n J D R F g A ρ) (hi : i ≤ k)
    (hq : q ∈ D) (hz : IsPrimitiveRoot z q) (hr : q ∉ R) :
    ‖observed n (averaged n J D R F g) z i‖ ≤ pairCost n J k D := by
  have hp := h.primes q hq
  have he := h.weighted hi (hz.norm'_eq_one hp.ne_zero)
  rw [Residues.removed_real Complex.ofRealHom h.ready h.sub h.cen hq hz.pow_eq_one
    (hz.ne_one hp.one_lt),if_neg hr,sub_zero] at he
  exact he

theorem Plan.mean_le (h : Plan n J D R F g A ρ) (hq : q ∈ R) (hw : ‖z‖ = 1) :
    ‖residueMean q (g q) z‖ ≤ slack J F/2 := by
  have hq' := h.pr q hq
  have ha : A q ≤ slack J F/2 := (single_le_sum
    (fun p hp => (abs_nonneg _).trans (h.budget.1 p hp 0 (h.pr p hp))) hq).trans h.budget.2
  rw [residueMean,norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity)]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (slack J F/2) ?_).trans_eq
    (by rw [card_range,nsmul_eq_mul,mul_comm]))
  intro j hj
  rw [norm_mul,norm_pow,hw,one_pow,mul_one,Complex.norm_real,Real.norm_eq_abs]
  exact (h.budget.1 q hq _ (mem_range.mp hj)).trans ha

theorem rescale {x S E : ℝ} {a : ℂ} (hs : 0 < S) (hx : |x-S| ≤ E) (ha : ‖a‖ ≤ S/2) :
    ‖((x/S:ℝ):ℂ)*a-a‖ ≤ E/2 := by
  rw [← sub_one_mul,← Complex.ofReal_one,← Complex.ofReal_sub,div_sub_one hs.ne',
    norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos hs]
  refine (mul_le_mul (div_le_div_of_nonneg_right hx hs.le) ha (norm_nonneg _)
    (div_nonneg ((abs_nonneg _).trans hx) hs.le)).trans_eq ?_
  field_simp

theorem modulate_zero (v : Residues.Seq ℝ) (n : ℕ) :
    Residues.modulate v (W n 0) = v := by
  ext j
  rw [Residues.modulate_value,W_zero,mul_one]

theorem Plan.matching (h : Plan n J D R F g A ρ)
    (hq : q ∈ R) (hz : IsPrimitiveRoot z q) (k : ℕ) :
    ‖observed n (averaged n J D R F g) z 0 - residueMean q (g q) z‖ ≤
      pairCost n J k D + J / (n:ℝ) / 2 := by
  have hp := h.primes q (h.sub hq)
  have hw := hz.norm'_eq_one hp.ne_zero
  have he := h.weighted (Nat.zero_le k) hw
  rw [Residues.removed_real Complex.ofRealHom h.ready h.sub h.cen (h.sub hq) hz.pow_eq_one
    (hz.ne_one hp.one_lt),if_pos hq,modulate_zero,pack_mass] at he
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add he (rescale h.slack_pos (spare_cost h.pos h.fits h.bound) (h.mean_le hq hw)))

end
end Arithmetic.ContinuousTime
