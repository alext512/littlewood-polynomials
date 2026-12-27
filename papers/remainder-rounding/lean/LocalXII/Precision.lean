import LocalXII.BandWeight
import Mathlib.RingTheory.AdjoinRoot

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Cost
open SignReserve Schedule Compression
open scoped Classical
variable {n d s j D u v q b : ℕ} {m g : ℕ → ℕ} {mode : Option ℤ}
  {L P G T : ℤ[X]} {A B W : ℝ[X]} {x y : ℝ}

abbrev Residue (P : ℤ[X]) := AdjoinRoot (P.map toReal)
def rep (P : ℤ[X]) := AdjoinRoot.mk (P.map toReal)
def take (hp : P.Monic) := AdjoinRoot.modByMonicHom (hp.map toReal)

theorem take_rep (hp : P.Monic) (A : ℝ[X]) :
    take hp (rep P A) = A %ₘ P.map toReal :=
  AdjoinRoot.modByMonicHom_mk _ _

theorem rep_take (hp : P.Monic) (z : Residue P) : rep P (take hp z) = z :=
  AdjoinRoot.mk_leftInverse _ _

theorem take_low (c : Circle D P) (z : Residue P) : (take c.monic z).natDegree ≤ D := by
  calc
    _ = (take c.monic (rep P (take c.monic z))).natDegree := by rw [rep_take]
    _ ≤ D := by
      rw [take_rep]
      exact natDegree_modByMonic_le _ (c.monic.map toReal) |>.trans (natDegree_map_le.trans c.size)

/-- Shared scaling integer q and coefficient bound 2^b in the power basis. -/
def Precise {P : ℤ[X]} (hp : P.Monic) (q b : ℕ) (z : Residue P) :=
  Scales q (take hp z) ∧ Height b (take hp z)

variable {a h k : ℕ} {p : P.Monic} {z z' : Residue P}

theorem precision (c : Circle D P) (u : Scales q A) (v : Height b A) (d : A.natDegree ≤ n) :
    Precise c.monic q (b+mapBits D n) (rep P A) := by
  unfold Precise
  rw [take_rep]
  exact ⟨u.rem c.monic,v.rem c d⟩

theorem Precise.raise (h : Precise p q a z) (le : a ≤ b) : Precise p q b z :=
  ⟨h.1,h.2.mono le⟩

theorem Precise.plus (h : Precise p u a z) (h' : Precise p v b z') :
    Precise p (u*v) (max a b+1) (z+z') := by
  unfold Precise
  rw [_root_.map_add]
  have s := h'.1.offset u
  rw [Nat.mul_comm] at s
  exact ⟨(h.1.offset v).add s,(h.2.mono (le_max_left a b)).add (h'.2.mono (le_max_right _ _))⟩

theorem Precise.times (c : Circle D P) (h : Precise c.monic u a z)
    (h' : Precise c.monic v b z') :
    Precise c.monic (u*v) (a+b+Spec.digits D+mapBits D (D+D)) (z*z') := by
  have r := precision c (h.1.mul h'.1) (h.2.mul h'.2 (take_low c z))
    (natDegree_mul_le.trans (Nat.add_le_add (take_low c z) (take_low c z')))
  rwa [_root_.map_mul,rep_take,rep_take] at r

theorem scalar_precision (c : Circle D P) (a : Whole q x) (h : |x| ≤ 2^b) :
    Precise c.monic q (b+mapBits D 0) (rep P (C x)) := by
  refine precision c ?_ ?_ (by simp : (C x).natDegree ≤ 0)
  · intro i
    rw [coeff_C]
    split
    · exact a
    · exact whole_zero _
  · intro i
    rw [coeff_C]
    split
    · exact h
    · rw [abs_zero]; positivity

theorem monomial_precision (c : Circle D P) (k : ℕ) (le : k ≤ n) :
    Precise c.monic q (mapBits D n) (rep P (X^k)) := by
  rw [← Nat.zero_add (mapBits D n)]
  refine precision c ?_ ?_ (by rwa [natDegree_X_pow])
  · have h := mapped q (X^k)
    rwa [Polynomial.map_pow,map_X] at h
  · intro i
    rw [coeff_X_pow,pow_zero]
    split <;> simp

end Cost

end
end LocalXII
