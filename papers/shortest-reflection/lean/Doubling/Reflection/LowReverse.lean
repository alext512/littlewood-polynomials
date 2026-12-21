import Reflection.Action

open Finset
namespace Reflection

/-- Raw terms of degrees zero and one after the affine index change. -/
def movedSmall (n l : ℕ) (f : ℕ → ℤ) (d i : ℕ) :=
  if d = 0 then jet n l f 0 i else ((n:ℤ)-1)*jet n l f 0 i - jet n l f 1 i

variable {l n d i : ℕ} {f : ℕ → ℤ}

theorem raw_lower (hn : 3*l ∣ n) (hi : i < 3*l) (f : ℕ → ℤ) (hd : d < 2) :
    jet n l (star n f) d i = reverseCycle l (movedSmall n l f d) i := by
  let v (j : ℕ) := -(f j * ((n:ℤ)-1-j)^d)
  have e : jet n l (star n f) d i = weight n (3*l) (fun j => v (turn n j)) i := by
    unfold jet weight
    apply sum_congr rfl
    intro j hj
    dsimp only [star,v]
    rw [cast_turn (mem_sites.mp hj).1,sub_sub_cancel,neg_mul]
  rw [e, turn_weight hn hi, reverseCycle]
  rcases (show d = 0 ∨ d = 1 by omega) with rfl|rfl
  · simp [v,movedSmall,jet,weight,sum_neg_distrib]
  · simp only [movedSmall,one_ne_zero,if_false,jet,weight,mul_sum,← sum_sub_distrib,
      ← sum_neg_distrib]
    exact sum_congr rfl fun j _ => by unfold v; ring

theorem Lower.reversed (low : Lower n l f) (hn : 3*l ∣ n) : Lower n l (star n f) := by
  intro d hd i hi
  have e : basis l (jet n l (star n f) d) i = basis l (reverseCycle l (movedSmall n l f d)) i := by
    rw [basis,basis,raw_lower hn (by omega : i < 3*l) _ hd,
      raw_lower hn (by omega : i+l < 3*l) _ hd,raw_lower hn (by omega : i+2*l < 3*l) _ hd]
  rw [e,flip_basis hi]
  have z : basis l (movedSmall n l f d) (turn l i) = 0 := by
    have e0 := low 0 (by decide) _ (turn_lt hi)
    have e1 := low 1 (by decide) _ (turn_lt hi)
    simp only [basis,coords,Prod.ext_iff,Prod.fst_zero,Prod.snd_zero,sub_eq_zero] at e0 e1
    ext <;> simp [basis,coords,movedSmall,e0.1,e0.2,e1.1,e1.2]
  rw [z,mate_zero]

end Reflection
