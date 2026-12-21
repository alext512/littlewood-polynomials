import Arithmetic.Grade
import Symmetry.Shift

/-! Polynomial action on forward shifts. The same action is used on real
rows, integral sequences and complex conjugate projections. -/

namespace Arithmetic
open Finset Polynomial
noncomputable section

variable {R S : Type} [CommRing R] [CommRing S]

def stepEnd (R : Type) [CommRing R] : Module.End R (ℕ → R) where
  toFun := fun u j => u (j+1)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def drive (Q : R[X]) : Module.End R (ℕ → R) := aeval (stepEnd R) Q

theorem drive_mul (P Q : R[X]) (u : ℕ → R) :
    drive (P*Q) u = drive P (drive Q u) := by
  rw [drive,map_mul]; rfl

theorem drive_add (P Q : R[X]) (u : ℕ → R) :
    drive (P+Q) u = drive P u + drive Q u := by
  rw [drive,map_add]; rfl

theorem drive_sub (P Q : R[X]) (u : ℕ → R) :
    drive (P-Q) u = drive P u - drive Q u := by
  rw [drive,map_sub]; rfl

theorem drive_sum {ι : Type} (s : Finset ι) (P : ι → R[X]) (u : ℕ → R) (i : ℕ) :
    drive (∑ j ∈ s, P j) u i = ∑ j ∈ s, drive (P j) u i := by
  simp only [drive,_root_.map_sum,LinearMap.sum_apply,sum_apply]

theorem drive_C (r : R) (u : ℕ → R) (i : ℕ) :
    drive (C r) u i = r * u i := by
  rw [drive,aeval_C]; rfl

theorem drive_Xpow (d : ℕ) (u : ℕ → R) (i : ℕ) :
    drive (X^d) u i = u (i+d) := by
  induction d generalizing i with
  | zero => rw [pow_zero,drive,_root_.map_one,Nat.add_zero]; rfl
  | succ d ih =>
    rw [pow_succ',drive_mul]
    rw [show drive (X : R[X]) = stepEnd R by rw [drive,aeval_X]]
    change drive (X^d) u (i+1) = _
    rw [ih,show i+1+d=i+d.succ by omega]

theorem drive_range (Q : R[X]) (u : ℕ → R) (i : ℕ) {n : ℕ} (hn : Q.natDegree < n) :
    drive Q u i = ∑ j ∈ range n, Q.coeff j * u (i+j) := by
  conv_lhs => rw [← word_of_coeff (show 0 < n by omega) (show Q.natDegree ≤ n-1 by omega)]
  simp only [wordPoly,drive_sum,drive_mul,drive_C,drive_Xpow]

theorem drive_act (P : ℤ[X]) (u : ℕ → R) :
    drive (P.map (Int.castRingHom R)) u = Symmetry.act P u := by
  funext i
  rw [drive_range _ _ _ (natDegree_map_le.trans_lt (Nat.lt_succ_self _)),
    Symmetry.act_range _ _ _ (Nat.lt_succ_self _)]
  simp only [coeff_map,Int.coe_castRingHom]

theorem drive_map (f : R →+* S) (Q : R[X]) (u : ℕ → R) (i : ℕ) :
    drive (Q.map f) (fun j => f (u j)) i = f (drive Q u i) := by
  rw [drive_range _ _ _ (natDegree_map_le.trans_lt (Nat.lt_succ_self _)),
    drive_range _ _ _ (Nat.lt_succ_self _)]
  simp only [coeff_map,_root_.map_sum,_root_.map_mul]

theorem drive_shift (P : R[X]) (u : ℕ → R) (i j : ℕ) :
    drive P (fun k => u (j+k)) i = drive P u (j+i) := by
  rw [drive_range _ _ _ (Nat.lt_succ_self _),drive_range _ u _ (Nat.lt_succ_self _)]
  simp only [add_assoc]

theorem drive_congr {P : R[X]} {u v : ℕ → R} {i : ℕ}
    (h : ∀ j ≤ P.natDegree, u (i+j) = v (i+j)) : drive P u i = drive P v i := by
  rw [drive_range _ _ _ (Nat.lt_succ_self _),drive_range _ _ _ (Nat.lt_succ_self _)]
  exact sum_congr rfl fun j hj => by rw [h _ (Nat.le_of_lt_succ (mem_range.mp hj))]

theorem drive_kill {P Q : R[X]} {u : ℕ → R} (h : P ∣ Q) (hu : drive P u = 0) :
    drive Q u = 0 := by
  obtain ⟨A,rfl⟩ := h
  rw [mul_comm,drive_mul,hu,map_zero]

end
end Arithmetic
