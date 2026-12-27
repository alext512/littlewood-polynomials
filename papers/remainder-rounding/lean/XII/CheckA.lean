import XII.PartA

/-! Independent statement comparisons for Part A with explicit inequalities, sites, remainders, counts and both reflection conventions. -/
namespace XII
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

variable {n k : ℕ} {a : Bool} {c : ℝ} {H G : ℤ[X]} {W : ℝ[X]}

theorem finite_conditions :
    Guards n k ↔
      (0 < k ∧ (2*k)^4 ≤ n) ∧ Even n ∧ 18 * (F167.firstD (raised n k))^7 ≤ n ∧
      2 * F167.delta (raised n k) n (F167.firstD (raised n k)) ≤ 1 ∧
      4 * (∑ d ∈ (Icc 1 (4*k)).erase 1, copies n k d * (d-1)) ≤ n ∧
      4 * (gain n k:ℝ) * 2^k / ((((n+3)/4:ℕ):ℝ) * ((n/(4*k):ℕ):ℝ)^k) ≤
        F167.delta (raised n k) n (F167.firstD (raised n k)) := by
  constructor
  · intro h
    exact ⟨⟨h.pos,h.long⟩,h.even,h.many,h.margin,h.span,h.step⟩
  rintro ⟨⟨hp,hl⟩,he,hg,hm,hs,ht⟩
  exact ⟨⟨hp,hl⟩,he,hg,hm,hs,ht⟩

theorem finite_pass (hk : 0 < k) (hn : k < n) :
    Test n k a c ↔
      ∃ (H : ℤ[X]) (W : ℝ[X]), H.natDegree < n ∧ W.natDegree < n ∧
        (∀ i < n, Odd (H.coeff i)) ∧ (X-1)^k ∣ H ∧ (∀ i < n, |W.coeff i| ≤ c) ∧
        W %ₘ (modulus n k).map (Int.castRingHom ℝ) =
          (H %ₘ modulus n k).map (Int.castRingHom ℝ) ∧
        (a = true → ∀ i < n, H.coeff (n-1-i) = (-1:ℤ)^k * H.coeff i) := by
  have hm := raw_monic hk hn
  constructor
  · rintro ⟨G,V,hg,ha⟩
    refine ⟨G,V,hg.gradeZ,hg.gradeR,hg.odd,hg.order,hg.box,?_,ha⟩
    rw [map_modByMonic _ hm,mod_eq_iff (hm.map _)]
    exact hg.agree
  rintro ⟨G,V,hg,hv,ho,hy,hb,he,ha⟩
  rw [map_modByMonic _ hm,mod_eq_iff (hm.map _)] at he
  exact ⟨G,V,⟨hg,hv,ho,hy,hb,he⟩,ha⟩

theorem necessity (hg : G.natDegree < n) (hs : ∀ i < n, G.coeff i = 1 ∨ G.coeff i = -1)
    (hy : (X-1)^k ∣ G) (hr : a = true → ∀ i < n, G.coeff (n-1-i) = (-1:ℤ)^k * G.coeff i) :
    Test n k a 1 :=
  outer ⟨hg,hs⟩ hy hr

theorem retaining (hg : Guards n k)
    (hH : H.natDegree < n) (hW : W.natDegree < n)
    (ho : ∀ i < n, Odd (H.coeff i)) (hy : (X-1)^k ∣ H)
    (hb : ∀ i < n, |W.coeff i| ≤ 1-slack n k)
    (he : W %ₘ (modulus n k).map (Int.castRingHom ℝ) =
      (H %ₘ modulus n k).map (Int.castRingHom ℝ))
    (hr : a = true → ∀ i < n, H.coeff (n-1-i) = (-1:ℤ)^k * H.coeff i) :
    ∃ S : Finset ℤ[X], Real.exp (n*slack n k/16) ≤ (S.card:ℝ) ∧
      ∀ G ∈ S, (G.natDegree < n ∧ ∀ i < n, G.coeff i = 1 ∨ G.coeff i = -1) ∧
        ((X-1)^k ∣ G ∧ ¬(X-1)^(k+1) ∣ G) ∧ G %ₘ modulus n k = H %ₘ modulus n k ∧
        (a = true → ∀ i < n, G.coeff (n-1-i) = (-1:ℤ)^k * G.coeff i) ∧
        (a = false → (¬∀ i < n, G.coeff (n-1-i) = 1 * G.coeff i) ∧
          (¬∀ i < n, G.coeff (n-1-i) = -1 * G.coeff i)) := by
  rw [map_modByMonic _ hg.monic,mod_eq_iff (hg.monic.map _)] at he
  have hc : Common n k H W (1-slack n k) := ⟨hH,hW,ho,hy,hb,he⟩
  obtain ⟨_,hu,hf⟩ := finite_inner hg hc
  change Count n k H (fun G => Meets a n k G.coeff ∧ (a = false → Neither n G))
  cases a
  · simpa only [Meets,Bool.false_eq_true,false_implies,true_and,true_implies] using hu
  simpa only [Meets,Bool.true_eq_false,false_implies,and_true,true_implies] using hf (hr rfl)

end
end XII
