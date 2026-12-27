import LocalXII.Spectrum
import LocalXII.Extension

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

open SignReserve
variable {G L H : ℤ[X]} {W : ℝ[X]} {d n k : ℕ} {f : ℕ → ℤ}

def Exactly (k : ℕ) (Q : ℤ[X]) := (X-1)^k ∣ Q ∧ ¬(X-1)^(k+1) ∣ Q

theorem Agree.prefix (h : Signed L d) (c : GcdOf L d G) (hg : H.natDegree < n)
    (wg : W.natDegree < n) (ok : Agree G H W) :
    pref G W.coeff n = pref G (castZ H.coeff) n := by
  rw [pref_eq_iff h c,pack_cast,pack_back hg,pack_back wg]
  exact ok

theorem at_one_dvd (k : ℕ) (P : ℤ[X]) :
    (X-1)^k ∣ P ↔ ∀ i < k, (taylor (1:ℤ) P).coeff i = 0 := by
  simp only [taylor_coeff,← taylor_dvd_iff, _root_.map_one]

theorem same_jets {P Q : ℤ[X]} (preserve : (X-1)^k ∣ P-Q) :
    ∀ i < k, (taylor (1:ℤ) P).coeff i = (taylor (1:ℤ) Q).coeff i := by
  intro i hi
  have eq := (at_one_dvd _ _).mp preserve i hi
  rwa [_root_.map_sub,coeff_sub,sub_eq_zero] at eq

theorem neq_order (nz : jet 1 k (H.map toC) ≠ 0) : ¬ (X-1)^(k+1) ∣ H := by
  intro h
  apply nz
  apply jet_flat
  have h' := Polynomial.map_dvd toC h
  rw [Polynomial.map_pow,Polynomial.map_sub,map_X,Polynomial.map_one] at h'
  rw [_root_.map_one]
  exact h'

theorem Exactly.congr {P Q : ℤ[X]} (atP : Exactly k P)
    (same : (X-1)^(k+1) ∣ Q-P) : Exactly k Q := by
  have old := (pow_dvd_pow (X-1 : ℤ[X]) (Nat.le_succ k)).trans same
  exact ⟨(dvd_sub_left atP.1).mp old,fun h => atP.2 ((dvd_sub_right h).mp same)⟩

theorem power_to_gcd (c : GcdOf L d G) (k : ℕ) (dv : (X-1)^k ∣ L) : (X-1)^k ∣ G := by
  apply c.greatest
  intro i _
  have sub := _root_.map_dvd (expand ℤ (i+1)) dv
  rw [_root_.map_pow,_root_.map_sub,expand_X,_root_.map_one] at sub
  apply dvd_trans _ sub
  apply pow_dvd_pow_of_dvd
  rw [show (1:ℤ[X]) = C 1 by rw [_root_.map_one],dvd_iff_isRoot]
  simp [IsRoot]

theorem pair_replace {h : ℕ → ℤ} {w : ℕ → ℝ} {mode : Option ℤ}
    (p : PairSpec n h w mode) :
    PairSpec n (pack n h).coeff (pack n w).coeff mode := by
  cases mode with
  | none => exact trivial
  | some σ =>
    refine ⟨p.1,p.2.1,fun i hi => ?_,fun i hi => ?_⟩
    · rw [pack_coeff _ (by omega),pack_coeff _ hi,p.2.2.1 i hi]
    · rw [pack_coeff _ (by omega),pack_coeff _ hi,p.2.2.2 i hi]

end
end LocalXII
