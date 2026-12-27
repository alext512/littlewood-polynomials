import LocalXII.RefRead
import LocalXII.Vector

namespace LocalXII
open Polynomial Finset Arithmetic
noncomputable section

namespace Compression
open scoped Classical
variable {n d s t i h j u Z R D : ℕ} {g : ℕ → ℕ} {z : ℂ}

open SignReserve
variable {L G : ℤ[X]} {b : ℕ}

def toWord (G : ℤ[X]) (x : Vec G) : ℝ[X] :=
  pack G.natDegree fun i => if h : i < G.natDegree then x ⟨i,h⟩ else 0

def fromWord (G : ℤ[X]) (Q : ℝ[X]) : Vec G := fun j => Q.coeff j.val

theorem to_from (G : ℤ[X]) (Q : ℝ[X]) (lo : Q.natDegree < G.natDegree) :
    toWord G (fromWord G Q) = Q := by
  ext i
  rw [toWord,site]
  split
  next h => simp [h,fromWord]
  next h => exact (coeff_eq_zero_of_natDegree_lt (lo.trans_le (le_of_not_gt h))).symm

theorem in_sum {B : Type} [CommRing B] (P : B[X]) (_hp : P.Monic)
    (m : ℕ) (Q : ℕ → B[X]) :
    (∑ i ∈ range m, Q i)%ₘ P = ∑ i ∈ range m, Q i%ₘ P := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ,Finset.sum_range_succ,add_modByMonic _ _,ih]

theorem term_mod (G : ℤ[X]) (hp : G.Monic) (a : ℝ) (i : ℕ) :
    (C a * X^i)%ₘ G.map toReal = C a * ((X^i%ₘ G).map toReal) := by
  rw [Polynomial.map_modByMonic toReal hp,Polynomial.map_pow,map_X,← rem_scale (hp.map toReal)]
  rcases Nat.eq_zero_or_pos G.natDegree with zero|pos
  · have eq : G = 1 := by
      have e := eq_C_of_natDegree_eq_zero zero
      have c : G.coeff 0 = 1 := by rw [← zero]; exact hp
      exact e.trans (by rw [c,map_one])
    simp [eq]
  apply (modByMonic_eq_self_iff (hp.map toReal)).mpr
  rw [degree_eq_natDegree (hp.map toReal).ne_zero,hp.natDegree_map]
  have ne : G.map toReal ≠ 1 := by
    intro e
    have h := hp.natDegree_map toReal
    rw [e,natDegree_one] at h
    omega
  have sm := (natDegree_C_mul_le a ((X^i)%ₘ G.map toReal)).trans_lt
    ((natDegree_modByMonic_lt _ (hp.map toReal) ne).trans_eq (hp.natDegree_map toReal))
  exact degree_le_natDegree.trans_lt (by exact_mod_cast sm)

theorem vector (G : ℤ[X]) (hp : G.Monic) (f : ℕ → ℝ) (b : ℕ) :
    fromWord G (pack b f %ₘ G.map toReal) = pref G f b := by
  ext j
  rw [fromWord,pack,in_sum _ (hp.map toReal),finset_sum_coeff,pref,Finset.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [term_mod G hp,coeff_C_mul,coeff_map]
  rfl

theorem full (h : Signed L d) (c : GcdOf L d G) (f : ℕ → ℝ) (b : ℕ) :
    toWord G (pref G f b) = pack b f %ₘ G.map toReal := by
  rw [← vector G c.monic]
  refine to_from _ _ ?_
  have ne : G.map toReal ≠ 1 := by
    intro e
    have hg := c.monic.natDegree_map toReal
    rw [e,natDegree_one] at hg
    exact (c.rank h).1.ne hg
  exact (natDegree_modByMonic_lt _ (c.monic.map toReal) ne).trans_eq
    (c.monic.natDegree_map _)

end Compression

end
end LocalXII
