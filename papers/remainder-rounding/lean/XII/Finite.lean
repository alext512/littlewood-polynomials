import XII.Average
import F167.Polynomials

/-! Exact-order transfer to distinct sign polynomials with the full prescribed remainder. -/
namespace XII
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

variable {n k : ℕ} {H A G : ℤ[X]} {W V : ℝ[X]} {Q : (ℕ → ℤ) → Prop}

theorem Range.top (h : Range n k) : (X-1)^(k+1) ∣ enlarged n k := by
  rw [h.enlarged_eq,pow_succ']
  exact mul_dvd_mul_left _ h.at_one

theorem Prepared.transfer (h : Prepared n k H A V) (hr : Range n k)
    (he : G %ₘ enlarged n k = A %ₘ enlarged n k) :
    OrderEq k G ∧ G %ₘ modulus n k = H %ₘ modulus n k := by
  have hd := (mod_eq_iff hr.monic_enlarged).mp he
  have ht := hr.top.trans hd
  have hf : modulus n k ∣ G-H := by
    simpa only [sub_add_sub_cancel] using dvd_add (hr.modulus_dvd.trans hd) h.mod_dvd
  refine ⟨⟨(dvd_sub_left h.exact.1).mp
    ((pow_dvd_pow _ (Nat.le_succ k)).trans ht),fun e => ?_⟩,(mod_eq_iff hr.monic).mpr hf⟩
  exact h.exact.2 ((dvd_sub_right e).mp ht)

theorem Prepared.count (h : Prepared n k H A V) (hr : Range n k)
    (hm : F167.Many n (enlarged n k) A (Real.exp (n * halfSlack n k / 8)) Q) :
    Count n k H (fun G => Q G.coeff) := by
  obtain ⟨S,hc,hs⟩ := hm
  refine ⟨S,?_,?_⟩
  · rwa [slack,show (n:ℝ)*(2*halfSlack n k)/16 = n*halfSlack n k/8 by ring]
  intro G hg
  obtain ⟨hd,hb,he,hq⟩ := hs G hg
  obtain ⟨ht,hf⟩ := h.transfer hr he
  exact ⟨⟨hd,hb⟩,ht,hf,hq⟩

theorem Prepared.reconstruct (h : Prepared n k H A V) (hg : Guards n k)
    (ho : ∀ i < n, Odd (H.coeff i)) :
    Count n k H (Neither n) ∧
    (Mirror n k A.coeff → F167.reflects n (((-1:ℤ)^k:ℤ):ℝ) V.coeff →
      Count n k H (fun G => Mirror n k G.coeff)) := by
  have he : V %ₘ (enlarged n k).map toReal = (A %ₘ enlarged n k).map toReal := by
    rw [map_modByMonic toReal hg.monic_enlarged,mod_eq_iff (hg.monic_enlarged.map _)]
    exact h.agree
  obtain ⟨hu,hf⟩ := F167.polynomial_reconstruction (raised n k) n hg.mono ⟨_,hg.support⟩
    hg.rank_pos hg.many hg.finite.margin A V h.gradeZ h.gradeR
    (odd_of_even_shift ho h.same) h.box he
  exact ⟨h.count hg.toRange hu,fun ha hv => h.count hg.toRange
    (hf hg.even _ (neg_one_pow_eq_or ℤ k) ha hv)⟩

/-- Part A, Theorem 1, all finite positive conclusions. Each prescription is
retained in full. An unrestricted input class always gives the neither case. -/
theorem finite_inner (h : Guards n k) (hc : Common n k H W (1-slack n k)) :
    Count n k H (fun _ => True) ∧ Count n k H (Neither n) ∧
      (Mirror n k H.coeff → Count n k H (fun G => Mirror n k G.coeff)) := by
  obtain ⟨A,V,ha,_⟩ := h.prepare hc
  have hu := (ha.reconstruct h hc.odd).1
  refine ⟨hu.all,hu,?_⟩
  intro hm
  obtain ⟨D,T,hd,hm',ht⟩ := h.prepare_fixed hc hm
  exact (hd.reconstruct h hc.odd).2 hm' ht

theorem finite_test (h : Guards n k) {r : Bool} (ht : Test n k r (1-slack n k)) :
    ∃ H W, Common n k H W (1-slack n k) ∧ Meets r n k H.coeff ∧
      Count n k H (fun G => Meets r n k G.coeff ∧ (r = false → Neither n G)) := by
  obtain ⟨H,W,hc,hm⟩ := ht
  obtain ⟨_,hu,hf⟩ := finite_inner h hc
  refine ⟨H,W,hc,hm,?_⟩
  cases r
  · simpa only [Meets,Bool.false_eq_true,false_implies,true_and,true_implies] using hu
  simpa only [Meets,Bool.true_eq_false,false_implies,and_true,true_implies] using hf (hm rfl)

theorem Count.exists (h : Count n k H (fun G => Q G.coeff)) :
    ∃ G, Littlewood n G ∧ OrderEq k G ∧ G %ₘ modulus n k = H %ₘ modulus n k ∧ Q G.coeff := by
  obtain ⟨S,hs,hh⟩ := h
  have hp := lt_of_lt_of_le (Real.exp_pos _) hs
  obtain ⟨G,hg⟩ := card_pos.mp (by exact_mod_cast hp : 0 < S.card)
  exact ⟨G,hh G hg⟩

end
end XII
