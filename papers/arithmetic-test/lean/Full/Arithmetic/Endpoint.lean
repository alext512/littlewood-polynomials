import Arithmetic.Conditioning

/-! Discharge the endpoint hypothesis of Margin.Readback. -/
namespace Arithmetic
open Finset Polynomial
noncomputable section

def colPoly (p : Margin.Column) := wordPoly ℂ (p.degree+1) p.coeff

theorem colPoly_eval (p : Margin.Column) (z : ℂ) : eval z (colPoly p) = p.eval z := by
  simp only [colPoly,wordPoly,eval_finset_sum,eval_mul,eval_C,eval_pow,eval_X,Margin.Column.eval]

theorem colPoly_degree (p : Margin.Column) : (colPoly p).natDegree ≤ p.degree := by
  simpa only [Nat.add_sub_cancel] using word_degree (p.degree+1) p.coeff

variable {ι : Type} [Fintype ι] {F : Margin.Family ι} {D b N : ℕ}

def rebased (F : Margin.Family ι) (c : ι → ℕ → ℂ) (b N : ℕ) (i : ι) :=
  rescale (colPoly (F.rows c i)) ((b:ℝ)/N)

omit [Fintype ι] in
theorem rebased_zero (F : Margin.Family ι) (c : ι → ℕ → ℂ) (b N : ℕ) (i : ι) :
    eval (0:ℂ) (rebased F c b N i) = (F.rows c i).eval 0 := by
  simp [rebased,rescale,eval_comp,colPoly_eval]

theorem train_represents {c : ι → ℕ → ℂ} {h : ℕ → ℝ}
    (hu : Margin.Represents N (F.rows c) h) (hb : 0 < b) (j : ℕ) (hj : j < N) :
    train F (rebased F c b N) b j = h j := by
  have he : (b:ℝ)/N * Margin.node b j = Margin.node N j := by
    have := Nat.zero_lt_of_lt hj
    rw [Margin.node,Margin.node]
    field_simp
    ring
  rw [hu j hj,train,phasor]
  exact sum_congr rfl fun i _ => by rw [rebased,rescale_eval,he,colPoly_eval]; rfl

theorem Spectrum.edgeEstimate (hs : Spectrum F D) (hb : spacious b D) (hbN : b ≤ N) :
    Margin.EdgeEstimate F N b (D * condition D) := by
  intro c h hu _
  have hb0 := hb.pos hs.positive
  have hQ (i : ι) : (rebased F c b N i).natDegree ≤ D :=
    (rescale_degree _ _).trans ((colPoly_degree _).trans (hs.degree i))
  have hm : (∑ j ∈ range b, ‖train F (rebased F c b N) b j‖) = Margin.leftMass b h := by
    refine sum_congr rfl fun j hj => ?_
    rw [train_represents hu hb0 _ ((mem_range.mp hj).trans_le hbN),Complex.norm_real,Real.norm_eq_abs]
  have hw (i : ι) (_hi : i ∈ univ) :
      ‖(F.rows c i).eval 0‖ ≤ condition D * (Margin.leftMass b h/b) := by
    have he := hs.conditioning hb hQ i 0 ⟨le_rfl,zero_le_one⟩
    rwa [Complex.ofReal_zero,rebased_zero,hm] at he
  unfold Margin.Endpoint Margin.constants
  apply (sum_le_card_nsmul _ _ _ hw).trans
  rw [card_univ,nsmul_eq_mul,mul_assoc]
  have h0 : 0 ≤ Margin.leftMass b h := sum_nonneg fun _ _ => abs_nonneg _
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs.size) (by unfold condition; positivity)

end
end Arithmetic
