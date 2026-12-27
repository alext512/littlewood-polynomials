import LocalXII.Stage

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

variable {m g : ℕ → ℕ} {D n : ℕ} {A : ℝ} {mode : Option ℤ} {H : ℤ[X]} {W : ℝ[X]}

theorem stage_all {g : ℕ → ℕ} (hd : 1 ≤ D) (size : (layers D g).natDegree ≤ D)
    (long : 100*D^7 ≤ n) (p : Offer m g D n A)
    (fr : Frame n mode H W) (ok : Agree (layers D (shared m g)) H W) :
    ∃ T V, Staged m g D n mode (4*(D:ℝ)^8*A) H W T V := by
  by_cases need : ∃ t ∈ Icc 1 D, m t < g t
  · obtain ⟨s,e⟩ := finish_exists need
    have prior : (layers D (before g s)).natDegree ≤ D := e.shrink.le.trans size
    obtain ⟨T,V,pass⟩ := stage_all hd prior long (e.offer p) fr (by rwa [e.share])
    exact Staged.next e size long (e.payment p long (layer_bound e.mem size)) pass
  · push_neg at need
    have pos := p.one
    exact ⟨H,W,Staged.first hd (fun t ht => not_lt.mpr (need _ ht)) fr ok (by positivity)⟩
termination_by (layers D g).natDegree
decreasing_by exact e.shrink

/-- Part D §2. The real pair on the common layers can be extended to
any target product within the degree and order-index budgets. -/
theorem extend (hd : 1 ≤ D) (size : (layers D g).natDegree ≤ D)
    (long : 100*D^7 ≤ n) (p : Offer m g D n A)
    (fr : Frame n mode H W) (ok : Agree (layers D (shared m g)) H W) :
    ∃ T V, Frame n mode T V ∧ (layers D (shared m g) ∣ T-H) ∧
      Agree (layers D g) T V ∧ Protect m g T mode ∧ Patch (V-W) n (4*(D:ℝ)^9*A) := by
  obtain ⟨T,V,z⟩ := stage_all hd size long p fr ok
  have pos := p.one
  refine ⟨T,V,z.frame,z.keep,z.agree,z.protect,z.cost.weaken ?_⟩
  have le : ((layers D g).natDegree:ℝ) ≤ D := by exact_mod_cast size
  exact (mul_le_mul_of_nonneg_right le (by positivity : 0 ≤ 4*(D:ℝ)^8*A)).trans_eq (by ring)

theorem Patch.slack {δ : ℝ} {V : ℝ[X]} (hn : 0 < n)
    (change : Patch (V-W) n (4*(D:ℝ)^9*A))
    (ok : 48*(D:ℝ)^9*A ≤ n*δ) (slack : ∀ i < n, |W.coeff i| ≤ 1-δ) :
    ∀ i < n, |V.coeff i| ≤ 1 - 3*δ/4 := by
  intro i hi
  have small := change.point _ hi
  rw [coeff_sub,le_div_iff₀ (by exact_mod_cast hn)] at small
  have h : |V.coeff i-W.coeff i| ≤ δ/4 := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < n by positivity)
    linarith
  linarith [slack i hi,abs_sub_abs_le_abs_sub (V.coeff i) (W.coeff i)]

end
end LocalXII
