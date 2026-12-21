import Arithmetic.QuotientRoot

/-! The two quotient maps on classes used in (5) and (7). -/
namespace Arithmetic
open Finset Polynomial
noncomputable section

variable {V P : ℤ[X]}

def classRep (g : AdjoinRoot V) : ℤ[X] := Function.surjInv AdjoinRoot.mk_surjective g

theorem classRep_spec (g : AdjoinRoot V) : AdjoinRoot.mk V (classRep g) = g :=
  Function.surjInv_eq AdjoinRoot.mk_surjective _

theorem classRep_dvd (V G : ℤ[X]) :
    V ∣ classRep (AdjoinRoot.mk V G) - G :=
  AdjoinRoot.mk_eq_mk.mp (classRep_spec _)

def reduceTwo (g : AdjoinRoot V) : AdjoinRoot (V.map modTwo) :=
  AdjoinRoot.mk _ ((classRep g).map modTwo)

theorem reduceTwo_mk (V G : ℤ[X]) :
    reduceTwo (AdjoinRoot.mk V G) = AdjoinRoot.mk (V.map modTwo) (G.map modTwo) := by
  apply AdjoinRoot.mk_eq_mk.mpr
  simpa only [Polynomial.map_sub] using Polynomial.map_dvd modTwo (classRep_dvd V G)

def realData (P : ℤ[X]) (g : AdjoinRoot V) : ℝ[X] :=
  (P * classRep g).map toReal %ₘ (P * V).map toReal

theorem realData_mk (hp : P.Monic) (hv : V.Monic) (G : ℤ[X]) :
    realData P (AdjoinRoot.mk V G) = (P * G).map toReal %ₘ (P * V).map toReal := by
  rw [realData,← sub_eq_zero,← sub_modByMonic,modByMonic_eq_zero_iff_dvd ((hp.mul hv).map toReal)]
  rw [← Polynomial.map_sub,← mul_sub]
  exact Polynomial.map_dvd toReal (mul_dvd_mul_left _ (classRep_dvd V G))

theorem class_one (g : AdjoinRoot (1:ℤ[X])) : g = 0 := by
  rw [← classRep_spec g]
  exact AdjoinRoot.mk_eq_zero.mpr (one_dvd _)

def QuotientTest (n : ℕ) (r : Bool) (P : ℤ[X]) {s : Finset ℕ}
    (hs : ∀ i ∈ s, 0 < i) (g : AdjoinRoot (listPoly s)) (c : ℝ) : Prop :=
  P.map modTwo ∣ ones (ZMod 2) n ∧
  P.natDegree < n ∧
  reduceTwo g = AdjoinRoot.mk ((listPoly s).map modTwo) (ones (ZMod 2) n /ₘ P.map modTwo) ∧
  (r = true → g = AdjoinRoot.root (listPoly s)^(n-1-P.natDegree) * reciprocal hs g) ∧
  ∃ w : ℕ → ℝ, (∀ j < n, |w j| ≤ c) ∧
    wordPoly ℝ n w %ₘ (P * listPoly s).map toReal = realData P g

theorem quotient_test_iff {n : ℕ} (hn : 0 < n) (r : Bool) (hp : P.Monic)
    {s : Finset ℕ} (hs : ∀ i ∈ s, 0 < i) (G : ℤ[X]) (c : ℝ) :
    QuotientTest n r P hs (AdjoinRoot.mk (listPoly s) G) c ↔
      Feasible n r P (listPoly s) G c := by
  rw [QuotientTest,reduceTwo_mk,AdjoinRoot.mk_eq_mk,← quotient_mirror_iff, realData_mk hp (list_monic s)]
  simp only [Feasible,Admissible,← Realizes.remainder_iff hp (list_monic s)]
  constructor
  · rintro ⟨hd,_,h₂,hr,hw⟩
    exact ⟨⟨(Parity.quotient_iff hp).mpr ⟨hd,h₂⟩,hr⟩,hw⟩
  · rintro ⟨⟨hq,hr⟩,hw⟩
    exact ⟨hq.dvd,hq.degree hn hp,((Parity.quotient_iff hp).mp hq).2,hr,hw⟩

end
end Arithmetic
