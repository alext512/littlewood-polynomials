import Arithmetic.Scalar

/-! Association by units in ℤ[z], expressed by two polynomial
multipliers. This form gives the integer preimage used by rounding. -/
namespace Arithmetic
open Finset Polynomial
noncomputable section

def AssociatedAt (z x y : ℂ) : Prop :=
  ∃ A B : ℤ[X], x * aeval z A = y ∧ y * aeval z B = x

namespace AssociatedAt

variable {z x y w v : ℂ} {d : ℕ}

theorem refl (z x : ℂ) : AssociatedAt z x x := ⟨1,1,by simp⟩

theorem symm (h : AssociatedAt z x y) : AssociatedAt z y x := by
  obtain ⟨A,B,h1,h2⟩ := h
  exact ⟨B,A,h2,h1⟩

theorem trans (h : AssociatedAt z x y) (g : AssociatedAt z y w) : AssociatedAt z x w := by
  obtain ⟨A,B,h1,h2⟩ := h
  obtain ⟨C,D,h3,h4⟩ := g
  exact ⟨A*C,D*B,by rw [_root_.map_mul,← mul_assoc,h1,h3],
    by rw [_root_.map_mul,← mul_assoc,h4,h2]⟩

theorem mul (h : AssociatedAt z x y) (g : AssociatedAt z w v) : AssociatedAt z (x*w) (y*v) := by
  obtain ⟨A,B,h1,h2⟩ := h
  obtain ⟨C,D,h3,h4⟩ := g
  exact ⟨A*C,B*D,by rw [_root_.map_mul,mul_mul_mul_comm,h1,h3],
    by rw [_root_.map_mul,mul_mul_mul_comm,h2,h4]⟩

theorem pow (h : AssociatedAt z x y) (n : ℕ) : AssociatedAt z (x^n) (y^n) := by
  obtain ⟨A,B,h1,h2⟩ := h
  exact ⟨A^n,B^n,by rw [_root_.map_pow,← mul_pow,h1],by rw [_root_.map_pow,← mul_pow,h2]⟩

theorem prod {ι : Type} {s : Finset ι} {f g : ι → ℂ}
    (h : ∀ i ∈ s, AssociatedAt z (f i) (g i)) :
    AssociatedAt z (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact refl _ _
  | @insert i t hi ih =>
    rw [prod_insert hi,prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

theorem unit (hz : IsPrimitiveRoot z d) (hd : 0 < d) : AssociatedAt z z 1 := by
  refine ⟨X^(d-1),X,?_,by simp⟩
  rw [_root_.map_pow,aeval_X,← pow_succ',Nat.sub_add_cancel hd,hz.pow_eq_one]

theorem neg (z x : ℂ) : AssociatedAt z (-x) x := ⟨-1,-1,by simp⟩

theorem geometric (z : ℂ) (i : ℕ) :
    (1-z)*aeval z (ones ℤ i) = 1-z^i := by
  have he := congrArg (aeval z) (geom_sum_mul (X:ℤ[X]) i)
  simp only [map_mul,_root_.map_sub,_root_.map_pow,aeval_X,map_one] at he
  rw [ones,← neg_sub z,mul_comm,mul_neg,he,neg_sub]

theorem differences (hz : IsPrimitiveRoot z d) (hw : IsPrimitiveRoot w d) (hd : 0 < d) :
    AssociatedAt z (1-z) (1-w) := by
  letI : NeZero d := ⟨hd.ne'⟩
  obtain ⟨i,_,hi⟩ := hz.eq_pow_of_pow_eq_one hw.pow_eq_one
  obtain ⟨j,_,hj⟩ := hw.eq_pow_of_pow_eq_one hz.pow_eq_one
  refine ⟨ones ℤ i,(ones ℤ j).comp (X^i),by rw [geometric,hi],?_⟩
  rw [aeval_comp,_root_.map_pow,aeval_X,hi,geometric,hj]

end AssociatedAt
end
end Arithmetic
