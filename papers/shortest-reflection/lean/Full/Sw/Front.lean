import Sw.Flip
import Sw.Trim

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

variable {v : Tag} {s : Frame} {n i k q m d r u a b : ℕ} {F A G H D P Q S T : ℤ[X]} {σ : ℤ}

theorem mirror_split (l : T.natDegree ≤ m) (neg : reflect m T = -T)
    (even : C (2:ℤ) ∣ T) :
    ∃ U : ℤ[X], U.natDegree ≤ m ∧ C (2:ℤ) ∣ U ∧ T = U-reflect m U := by
  let f : Word := fun i => if i < m-i then T.coeff i else 0
  let U := poly (m+1) f
  have b : U.natDegree ≤ m := Nat.le_of_lt_succ (poly_len (Nat.succ_pos _))
  have g : ∀ i, U.coeff i = if i < m-i then T.coeff i else 0 := by
    intro i
    by_cases q : i ≤ m
    · exact Obstruction.polynomial_coeff (m+1) f i (by omega)
    rw [coeff_eq_zero_of_natDegree_lt (by omega : U.natDegree < i),if_neg (by omega)]
  refine ⟨U,b,?_,?_⟩
  · rw [C_dvd_iff_dvd_coeff] at even ⊢
    intro i
    rw [g]
    split
    · exact even i
    · exact dvd_zero _
  ext i
  rw [coeff_sub,coeff_reflect,g,g]
  by_cases q : i ≤ m
  · have e := congrArg (fun F : ℤ[X] => F.coeff i) neg
    dsimp only at e
    rw [coeff_reflect,revAt_le q,coeff_neg] at e
    rw [revAt_le q,Nat.sub_sub_self q]
    rcases lt_trichotomy i (m-i) with h|h|h
    · rw [if_pos h,if_neg (not_lt.mpr h.le),sub_zero]
    · rw [if_neg h.not_lt,if_neg h.symm.not_lt,sub_zero]
      rw [←h] at e
      omega
    · rw [if_neg (not_lt.mpr h.le),if_pos h,e]
      ring
  rw [revAt_eq_self_of_lt (by omega : m < i),sub_self,
    coeff_eq_zero_of_natDegree_lt (by omega : T.natDegree < i)]

theorem even_right (p : P.Monic) (e : C (2:ℤ) ∣ P*G) : C (2:ℤ) ∣ G := by
  have pm : (reduce 2 P).Monic := p.map (Int.castRingHom (ZMod 2))
  have h := (red_zero 2 _).mpr e
  rw [map_mul] at h
  exact (red_zero 2 _).mp ((mul_eq_zero.mp h).resolve_left pm.ne_zero)

theorem sign_identity (r : ℕ) : C ((-1:ℤ)^r)*C ((-1:ℤ)^r) = (1:ℤ[X]) := by
  rw [←map_mul,←mul_pow,neg_mul_neg,one_mul,one_pow,map_one]

end
end Shortest.Frequency
