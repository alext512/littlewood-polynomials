import XII.FacePlan
import XII.Witness

/-! Exact class semantics for Theorem 2 and the connection to the finite sign count on the full list. -/
namespace XII
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

variable {P Q n k L r d t Z j : ℕ} {m : ℕ → ℕ} {H G V U W D B : ℤ[X]} {z : ℂ} {w : ℝ[X]} {τ γ : ℝ}

def pureList (n k : ℕ) := (X-1:ℤ[X])^k *
  ∏ d ∈ (others k).filter IsPrimePow, cyclotomic d ℤ ^ copies n k d

theorem Range.pure_eq (h : Range n k) : pureList n k = layers (4*k) (pureRows n k) := by
  have he : pureRows n k 1 = k := by rw [pureRows,if_pos (Or.inl rfl),copies_one]
  rw [pureList,layers,← mul_prod_erase _ _ h.one_mem,he,cyclotomic_one,prod_filter]
  congr 1
  apply prod_congr rfl
  intro d hd
  by_cases hu : IsPrimePow d <;> simp [pureRows,(mem_erase.mp hd).1,hu]

/-- Both representatives live on the same initial interval. -/
structure RealPass (n k : ℕ) (τ : ℝ) (D G : ℤ[X]) : Prop where
  grade : G.natDegree < n
  odd : ∀ i < n, Odd (G.coeff i)
  vanishes : (X-1)^k ∣ G
  lift : ∃ W : ℝ[X], W.natDegree < n ∧ (∀ i < n, |W.coeff i| ≤ 1-τ) ∧
    W %ₘ (D.map toReal) = (G %ₘ D).map toReal

/-- The good class is attainable at exact order, and the bad one remains impossible
after one further deletion. This refers to the prescribed classes at one length. -/
structure Separation (n k Q r : ℕ) (τ : ℝ) (D G H : ℤ[X]) : Prop where
  monic : D.Monic
  good : RealPass n k τ D G
  bad : RealPass n k τ D H
  unchanged : D /ₘ (cyclotomic Q ℤ)^2 ∣ H-G
  multiplicity : cyclotomic Q ℤ^(r+2) ∣ D
  first : ∀ z : ℂ, IsPrimitiveRoot z Q →
    (∀ i < r+2, aeval z (hasseDeriv i G) = 0) ∧
    (∀ i < r, aeval z (hasseDeriv i H) = 0) ∧ aeval z (hasseDeriv r H) ≠ 0
  distinct : H %ₘ (D /ₘ cyclotomic Q ℤ) ≠ G %ₘ (D /ₘ cyclotomic Q ℤ)
  exact : ∃ W : ℤ[X], Littlewood n W ∧ OrderEq k W ∧ Neither n W ∧ W %ₘ D = G %ₘ D
  impossible : ∀ W : ℤ[X], Littlewood n W →
    W %ₘ (D /ₘ cyclotomic Q ℤ) ≠ H %ₘ (D /ₘ cyclotomic Q ℤ)
  impossible_full : ∀ W : ℤ[X], Littlewood n W → W %ₘ D ≠ H %ₘ D

theorem pass_of_lift (hm : D.Monic) (hw : OddWord n k false G) (hg : (X-1)^k ∣ G)
    (hl : ∃ W : ℝ[X], W.natDegree < n ∧ (∀ i < n, |W.coeff i| ≤ 1-τ) ∧
      D.map toReal ∣ W - G.map toReal) : RealPass n k τ D G := by
  obtain ⟨W,hw',hb,he⟩ := hl
  refine ⟨hw.grade,hw.odd,hg,W,hw',hb,?_⟩
  rw [map_modByMonic _ hm]
  exact (mod_eq_iff (hm.map _)).mpr he

theorem Common.weaken (h : Common n k G w (1-τ)) (hm : D.Monic)
    (hd : D ∣ modulus n k) : RealPass n k τ D G := by
  refine ⟨h.gradeZ,h.odd,h.order,w,h.gradeR,h.box,?_⟩
  rw [map_modByMonic _ hm]
  exact (mod_eq_iff (hm.map _)).mpr ((Polynomial.map_dvd _ hd).trans h.agree)

theorem Count.exact_on (h : Count n k G (Neither n)) (hr : Range n k)
    (hm : D.Monic) (hd : D ∣ modulus n k) :
    ∃ W : ℤ[X], Littlewood n W ∧ OrderEq k W ∧ Neither n W ∧ W %ₘ D = G %ₘ D := by
  obtain ⟨S,hc,hs⟩ := h
  have hp := lt_of_lt_of_le (Real.exp_pos _) hc
  obtain ⟨W,hw⟩ := card_pos.mp (by exact_mod_cast hp : 0 < S.card)
  obtain ⟨hl,ho,ha,hne⟩ := hs _ hw
  exact ⟨W,hl,ho,hne,(mod_eq_iff hm).mpr (hd.trans ((mod_eq_iff hr.monic).mp ha))⟩

theorem FullData.real_pass (g : FullData P Q n k L t Z τ G)
    (h : Tuned P Q r n k L t Z τ) (p : Frame.Prices Q n k r L (1/4))
    (hs : Frame.Room n (4*k) (Frame.amplitude n) τ) :
    ∃ W, Common n k G W (1-τ) := by
  obtain ⟨W,hw,hb,he⟩ := (Frame.full_face h g).lift p h g hs
  rw [← h.modulus_eq] at he
  exact ⟨W,g.word.grade,hw,g.word.odd,g.at_one h,hb,he⟩

theorem inward_count (h : Guards n k) (hm : slack n k ≤ τ)
    (hc : Common n k G w (1-τ)) : Count n k G (Neither n) :=
  (finite_inner h (H:=G) (W:=w)
    { hc with box := fun i hi => (hc.box i hi).trans (sub_le_sub_left hm 1) }).2.1

end
end XII
