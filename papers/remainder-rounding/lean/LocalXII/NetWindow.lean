import LocalXII.NetLocal

namespace LocalXII
open Polynomial Finset
noncomputable section

namespace Sampling
open scoped Classical
variable {d n r m k j i u q b t a h v : ℕ} {p : ℂ[X]} {x y : ℝ}

def stride (d m : ℕ) := 16*d*((d^3+1)*m)
def width (d m : ℕ) := stride d m * d^2

theorem stride_pos (hd : 0 < d) (hm : 0 < m) : 0 < stride d m := by
  unfold stride
  positivity

theorem wide (hd : 0 < d) (m : ℕ) : (d^3+1)*m ≤ width d m := by
  rw [width,stride]
  exact (Nat.le_mul_of_pos_left _ (by positivity : 0 < 16*d)).trans
    (Nat.le_mul_of_pos_right _ (by positivity))

theorem enough (d m : ℕ) : 2*width d m ≤ 32*(d+1)^6*m := by
  unfold width stride
  ring_nf
  omega

def Nearby (d n i j m : ℕ) :=
  (i + width d m < n ∧ i ≤ j*m ∧ j*m ≤ i + (d^3+1)*m) ∨
  (width d m ≤ i ∧ j*m ≤ i ∧ i ≤ j*m + (d^3+1)*m)

theorem side (hd : 0 < d) (hm : 0 < m) (room : 32*(d+1)^6*m < n) (hi : i < n) :
    ∃ a : ℕ, ∀ j ≤ d^3, (a+j)*m < n ∧ Nearby d n i (a+j) m := by
  have high := (enough d m).trans_lt room
  have div := Nat.div_add_mod i m
  have rem := Nat.mod_lt i hm
  have low := Nat.div_mul_le_self i m
  rw [mul_comm m] at div
  have w := wide hd m
  by_cases f : i + width d m < n
  · refine ⟨i/m+1,fun j hj => ?_⟩
    have := Nat.mul_le_mul_right m hj
    have le : (i/m+1+j)*m ≤ i+(d^3+1)*m := by
      rw [add_mul,add_mul,one_mul,add_mul,one_mul]
      omega
    refine ⟨by omega,Or.inl ⟨f,?_,le⟩⟩
    rw [add_mul,add_mul,one_mul]
    omega
  · have fit : d^3 ≤ i/m := (Nat.le_div_iff_mul_le hm).mpr
      ((Nat.mul_le_mul_right m (by omega : d^3 ≤ d^3+1)).trans (w.trans (by omega)))
    refine ⟨i/m-d^3,fun j hj => ?_⟩
    have le : (i/m-d^3+j)*m ≤ i := (Nat.mul_le_mul_right _ (by omega : i/m-d^3+j ≤ i/m)).trans low
    refine ⟨by omega,Or.inr ⟨by omega,le,?_⟩⟩
    rw [add_mul,Nat.sub_mul,add_mul,one_mul]
    omega

end Sampling

end
end LocalXII
