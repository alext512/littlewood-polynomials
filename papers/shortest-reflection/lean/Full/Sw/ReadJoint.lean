import Sw.Joint

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Symmetry
variable {s : Frame} {n m k G r d q L : ℕ} {u v w : Biased.Bias n}
  {x y g : Fin n → ℤ} {V : Biased.Table n d} {a : Biased.Mode d L}
  {z : Seq ℝ} {A : ℤ[X]} {bad : Finset ℕ}

open Reflection Rays
variable {f h : Shortest.Word}

def sectionOf (n : ℕ) (f : Word) (i : Fin n) : ℤ := f i.val

def extendFin (y : Fin n → ℤ) (i : ℕ) : ℤ := if l : i < n then y ⟨i,l⟩ else 0

@[simp] theorem section_extend (y : Fin n → ℤ) : sectionOf n (extendFin y) = y := by
  funext i; simp [sectionOf,extendFin]

theorem read_moment (q : ℕ) (f : Word) (hi : d < k) :
    reading (joint n k q) (sectionOf n f) ⟨d,by omega⟩ = Reflection.moment n f d := by
  rw [Reflection.moment,← Fin.sum_univ_eq_sum_range]
  simp [reading,joint,sectionOf,hi]

theorem read_class (k : ℕ) (f : Word) (hi : d < q) :
    reading (joint n k q) (sectionOf n f) ⟨k+d,by omega⟩ = slot q d (poly n f) := by
  rw [reading,poly,Obstruction.polynomial,map_sum,←Fin.sum_univ_eq_sum_range]
  simp only [read_term]
  simp [joint,sectionOf]

theorem read_match (f h : Word) (hq : 0 < q)
    (e : ∀ i, reading (joint n k q) (sectionOf n f) i =
      reading (joint n k q) (sectionOf n h) i) :
    (X-1)^k ∣ poly n f - poly n h ∧ X^q-1 ∣ poly n f - poly n h := by
  constructor
  · have x : poly n f - poly n h = poly n (fun i => f i-h i) := by
      simp only [poly,Obstruction.polynomial,map_sub,sub_mul,sum_sub_distrib]
    rw [x,←order_iff]
    intro i hi
    have t := e ⟨i,by omega⟩
    rw [read_moment _ _ hi,read_moment _ _ hi] at t
    simp only [Reflection.moment,sub_mul,sum_sub_distrib]
    exact sub_eq_zero.mpr t
  rw [cycle_iff hq]
  intro i hi
  rw [map_sub,sub_eq_zero,←read_class k _ hi,←read_class k _ hi]
  exact e _

theorem poly_recover (h : A.natDegree < n) :
    poly n A.coeff = A := by
  ext i
  rcases lt_or_ge i n with hi|hi
  · exact Obstruction.polynomial_coeff n _ _ hi
  rw [coeff_eq_zero_of_natDegree_lt ((poly_len (u:=A.coeff) (Nat.zero_lt_of_lt h)).trans_le hi),
    coeff_eq_zero_of_natDegree_lt (h.trans_le hi)]

theorem Reached.realizes (a : Reached (joint n k s.Q) (traceAt z n) (valuesOf A n) y)
    (l : A.natDegree < n) :
    Reflection.Signs n (extendFin y) ∧ (X-1)^k ∣ poly n (extendFin y)-A ∧
    X^s.Q-1 ∣ poly n (extendFin y)-A ∧
    ∀ i < n, |z i|=1 → (extendFin y i:ℝ) = z i := by
  have t := read_match (n:=n) (k:=k) (extendFin y) A.coeff s.qpos (by
    rw [section_extend]; exact a.total)
  rw [poly_recover l] at t
  refine ⟨?_,t.1,t.2,?_⟩
  · intro j hj; rw [extendFin,dif_pos hj]; exact a.sign _
  intro i hi w
  rw [extendFin,dif_pos hi]
  exact a.fixed ⟨i,hi⟩ w

end
end Shortest.Frequency
