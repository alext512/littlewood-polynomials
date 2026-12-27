import LocalXII.SystemD
import Arithmetic.Symmetrize

namespace LocalXII
open Polynomial Finset SignReserve
noncomputable section

namespace Input
variable {n d : ℕ} {mode : Option ℤ} {σ : ℤ} {P Q H K : ℤ[X]} {W : ℝ[X]}

def complete (mode : Option ℤ) (V U : ℤ[X]) :=
  match mode with
  | none => V + 2*U
  | some _ => V + U

theorem clear_size {V U : ℤ[X]} (hp : P.Monic) (hV : Binary P V)
    (e : debt P K n mode V = 4*U) : Short P (complete mode V U) := by
  have s : Short P U := by
    intro i hi
    have z : (debt P K n mode V).coeff i = 0 := short_rem hp _ _ hi
    rw [e,show (4:ℤ[X]) = C 4 by rw [map_ofNat],coeff_C_mul] at z
    omega
  cases mode with
  | some => exact hV.1.add s
  | none => rw [complete,two_mul]; exact hV.1.add (s.add s)

theorem clear_debt {V U : ℤ[X]} (hn : 0 < n) (fr : Frame n mode H W)
    (hp : P.Monic) (recip : P ∣ P.reverse) (sz : P.natDegree < n)
    (hV : Binary P V) (e : debt P (H%ₘ P) n mode V = 4*U) :
    P ∣ lifted n mode (complete mode V U) - H := by
  let Y := H - lifted n mode V
  have fit := lifted_frame hn fr (hV.1.small.trans_lt sz)
  have old := fr.foldZ.sub fit.foldZ
  have low : Y.natDegree < n :=
    (natDegree_sub_le _ _).trans_lt (max_lt fr.fitZ fit.fitZ)
  have r : Y%ₘ P = 4*U := (debt_eq hp H V mode n).symm.trans e
  have rem : P ∣ 4*U - Y := by rw [← r]; exact residue hp Y
  have small : (4*U-Y).natDegree < n := by
    rw [← r]
    exact (natDegree_sub_le _ _).trans_lt (max_lt (natDegree_modByMonic_le_left.trans_lt low) low)
  cases mode with
  | none =>
    rw [complete,lift_sum,mix]
    convert rem using 1
    unfold Y
    ring
  | some σ =>
    have h := mix_member small recip rem (some σ)
    rw [mix_sub,show mix n Y (some σ) = Y + C _ * reflect (n-1) Y from rfl,show C _ * reflect (n-1) Y = Y from old σ rfl,← two_mul,
      show 4*U = 2*(2*U) by ring,mix_two,mix_two] at h
    apply Arithmetic.monic_dvd_twice hp
    rw [complete,lift_sum]
    convert h using 1
    unfold Y
    ring

theorem system_correct {V U : ℤ[X]} (hn : 0 < n) (fr : Frame n mode H W)
    (hp : P.Monic) (recip : P ∣ P.reverse) (sz : P.natDegree < n)
    (hV : Binary P V) (e : debt P (H%ₘ P) n mode V = 4*U) :
    let Q := complete mode V U
    Short P Q ∧ Frame n mode (lifted n mode Q) W ∧ P ∣ lifted n mode Q-H := by
  have ss := clear_size hp hV e
  exact ⟨ss,lifted_frame hn fr (ss.small.trans_lt sz),clear_debt hn fr hp recip sz hV e⟩

end Input

end
end LocalXII
