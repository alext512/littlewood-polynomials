import Arithmetic.GroupExponent

/-! A fixed-η form of the optimization in §23. If c > 1/8, set
q = z + c. The necessary inequalities x/q < b − 3η and
2x/q < 1 + q − 4η leave an open interval of choices of a.
The second inequality follows by completing the square at q = 1/2.
No limiting exchange between different groups is needed. -/
namespace Arithmetic
open Filter
open scoped Topology
noncomputable section

variable {b c v x η q : ℝ} {M K P : ℕ → ℕ} {R : ℕ → Bool}

theorem factor_ge (hx : 0 ≤ x) (hb : 0 < b) (hbv : b ≤ v) :
    x ≤ factorExponent x b v :=
  le_add_of_nonneg_right (sub_nonneg.mpr (div_le_div_of_nonneg_left hx hb hbv))

theorem factor_close (hη : 0 < η) (hx : x < 1-η) (hv : 0 < 1-η) :
    x/b - η < factorExponent x b (1-η) := by
  have he : x/(1-η) < x+η := (div_lt_iff₀ hv).mpr (by
    linarith only [mul_lt_mul_of_pos_right hx hη])
  unfold factorExponent
  linarith

theorem choose_exponents (hx : 0 < x) (hb : 0 < b) (hη : 0 < η)
    (hη₁ : 2*η < c-1/8) (hη₂ : 8*η < x*c)
    (hq : x+c ≤ q) (hq' : x/b+c-η < q) (hu : q ≤ 1) :
    ∃ a θ : ℝ, 0 < a ∧ a < b-3*η ∧ max (x/a) (2*a-1+4*η) < θ ∧ θ < q := by
  have hc : 0 < c := by linarith
  have hq0 : 0 < q := by linarith
  have hxb : x < b := (div_lt_one hb).mp (by linarith)
  have he : x/q < b-3*η := by
    rw [div_lt_iff₀ hq0]
    have h₁ := mul_lt_mul_of_pos_right hq' hb
    have h₂ := mul_lt_mul_of_pos_right hxb hc
    have h₃ := mul_le_mul_of_nonneg_left hu hη.le
    have h₅ := mul_lt_mul_of_pos_right (show 2*η < c by linarith) hb
    linarith only [h₁,h₂,h₃,h₅,hη₂,hη,div_mul_cancel₀ x hb.ne']
  have hf : x/q < (1+q-4*η)/2 := by
    rw [div_lt_iff₀ hq0]
    linarith only [hq,hη₁,sq_nonneg (q-1/2),mul_le_mul_of_nonneg_left hu hη.le]
  obtain ⟨a,hal,hau⟩ := exists_between (lt_min he hf)
  obtain ⟨hab,haq⟩ := lt_min_iff.mp hau
  have ha := (div_pos hx hq0).trans hal
  have hxa : x/a < q := (div_lt_iff₀ ha).mpr (by
    rw [mul_comm]; exact (div_lt_iff₀ hq0).mp hal)
  obtain ⟨θ,hθ,hθ'⟩ := exists_between (max_lt hxa (show 2*a-1+4*η < q by linarith))
  exact ⟨a,θ,ha,hab,hθ,hθ'⟩

theorem GapGroup.exponent (g : GapGroup M K P R (1-η) b c) (h : Regime M K x)
    (hx : 0 < x) (hb : 0 < b) (hη : 0 < η) (hη' : η < 1-x) (hη₂ : 8*η < x*c) :
    c ≤ 1/8+2*η := by
  by_contra! hh
  have hbv := le_of_tendsto g.limit g.upper
  have hu := g.trivial h hb (by linarith)
  have he := factor_ge hx.le hb hbv
  have hf := factor_close (b := b) hη (show x < 1-η by linarith) (by linarith)
  obtain ⟨a,θ,ha,hab,hl,ht⟩ := choose_exponents hx hb hη (by linarith) hη₂
    (add_le_add he le_rfl) (by linarith) hu
  exact (not_le_of_gt ht) (g.spacing h hη hη' ha hab hl (ht.trans_le hu))

end
end Arithmetic
