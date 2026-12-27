import XII.Guards

/-! Test semantics and outer necessity with the sign of the request. -/
namespace XII
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

/-- A simultaneous test on the actual interval. W has no reflection hypothesis. -/
structure Common (n k : ℕ) (H : ℤ[X]) (W : ℝ[X]) (c : ℝ) : Prop where
  gradeZ : H.natDegree < n
  gradeR : W.natDegree < n
  odd : ∀ i < n, Odd (H.coeff i)
  order : (X-1)^k ∣ H
  box : ∀ i < n, |W.coeff i| ≤ c
  agree : (modulus n k).map toReal ∣ W - H.map toReal

def Test (n k : ℕ) (r : Bool) (c : ℝ) : Prop :=
  ∃ H W, Common n k H W c ∧ Meets r n k H.coeff

def Littlewood (n : ℕ) (G : ℤ[X]) : Prop :=
  G.natDegree < n ∧ ∀ i < n, G.coeff i = 1 ∨ G.coeff i = -1

def OrderEq (k : ℕ) (G : ℤ[X]) : Prop :=
  (X-1)^k ∣ G ∧ ¬ (X-1)^(k+1) ∣ G

def Neither (n : ℕ) (G : ℤ[X]) : Prop :=
  ¬ F167.reflects n 1 G.coeff ∧ ¬ F167.reflects n (-1) G.coeff

def Count (n k : ℕ) (H : ℤ[X]) (Q : ℤ[X] → Prop) : Prop :=
  ∃ S : Finset ℤ[X], Real.exp (n * slack n k / 16) ≤ (S.card:ℝ) ∧
    ∀ G ∈ S, Littlewood n G ∧ OrderEq k G ∧
      G %ₘ modulus n k = H %ₘ modulus n k ∧ Q G

variable {n k : ℕ} {r : Bool} {H G : ℤ[X]} {W : ℝ[X]} {c : ℝ}

theorem mod_eq_iff {R : Type} [CommRing R] {P H G : R[X]} (hp : P.Monic) :
    G %ₘ P = H %ₘ P ↔ P ∣ G - H := by
  rw [← modByMonic_eq_zero_iff_dvd hp,sub_modByMonic,sub_eq_zero]

theorem Common.remainder (h : Common n k H W c) (hr : Range n k) :
    W %ₘ (modulus n k).map toReal = (H %ₘ modulus n k).map toReal := by
  rw [map_modByMonic toReal hr.monic,mod_eq_iff (hr.monic.map _)]
  exact h.agree

theorem Common.lower (h : Common n k H W c) (hr : Range n k) :
    (X-1)^k ∣ W := by
  have he := dvd_add ((Polynomial.map_dvd toReal hr.at_one).trans h.agree)
    (Polynomial.map_dvd toReal h.order)
  rwa [sub_add_cancel,Polynomial.map_pow,Polynomial.map_sub,map_X,Polynomial.map_one] at he

theorem Littlewood.odd (h : Littlewood n H) : ∀ i < n, Odd (H.coeff i) := by
  intro i hi
  rcases h.2 i hi with e|e
  · rw [e]; exact odd_one
  rw [e]; exact odd_one.neg

theorem Littlewood.real (h : Littlewood n H) (ho : (X-1)^k ∣ H) :
    Common n k H (H.map toReal) 1 := by
  refine ⟨h.1,natDegree_map_le.trans_lt h.1,h.odd,ho,?_,by rw [sub_self]; exact dvd_zero _⟩
  intro i hi
  rw [coeff_map]
  rcases h.2 i hi with e|e <;> simp [e]

/-- At every pair, with the sign determined by the requested order. -/
theorem outer (h : Littlewood n H) (ho : (X-1)^k ∣ H) (hm : Meets r n k H.coeff) :
    Test n k r 1 := ⟨_,_,h.real ho,hm⟩

theorem Count.all (h : Count n k H (Neither n)) : Count n k H (fun _ => True) := by
  obtain ⟨S,hs,hh⟩ := h
  refine ⟨S,hs,?_⟩
  intro G hg
  obtain ⟨ha,hb,hc,_⟩ := hh G hg
  exact ⟨ha,hb,hc,trivial⟩

end
end XII
