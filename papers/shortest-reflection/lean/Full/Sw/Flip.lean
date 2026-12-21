import Sw.Grade

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

variable {v : Tag} {s : Frame} {n i k q m d r u a b : ℕ} {F A G H D P Q S T : ℤ[X]} {σ : ℤ}

theorem flip_one : (1:ℤ[X]).reverse = 1 := by
  unfold reverse
  rw [natDegree_one]
  simpa only [map_one,pow_zero,mul_one] using reflect_C (1:ℤ) 0

theorem flip_pow (F : ℤ[X]) (k : ℕ) :
    (F^k).reverse = F.reverse^k := by
  induction k with
  | zero => rw [pow_zero,pow_zero,flip_one]
  | succ k ih => rw [pow_succ,pow_succ,reverse_mul_of_domain,ih]

theorem flip_all (s : Frame) (f : Tag → ℕ) : (s.mult f).reverse = s.mult f := by
  unfold Frame.mult
  generalize he : s.tests=I
  have sub : I ⊆ s.tests := he.ge
  clear he
  induction I using Finset.induction_on with
  | empty => rw [prod_empty,flip_one]
  | @insert v I h ih =>
    rw [prod_insert h,reverse_mul_of_domain,flip_pow,
      flip_factor (Frame.member.mp (sub (mem_insert_self v I))).1,
      ih (fun w hw => sub (mem_insert_of_mem hw))]

theorem flip_first (r : ℕ) :
    (((X:ℤ[X])-1)^r).reverse = C ((-1:ℤ)^r)*(X-1)^r := by
  have t := flip_power 1
  rw [pow_one] at t
  rw [flip_pow,t,map_pow,map_neg,map_one,neg_eq_neg_one_mul (X-1),mul_pow]

theorem Frame.flip (s : Frame) (r : ℕ) :
    (s.beginning r).reverse = C ((-1:ℤ)^r)*s.beginning r := by
  rw [Frame.beginning,reverse_mul_of_domain,flip_all,flip_first,mul_assoc]

def Frame.guard (s : Frame) (r : ℕ) := s.beginning r * phi s.Q

theorem Frame.guard_monic (s : Frame) (r : ℕ) :
    (s.guard r).Monic := (s.beginning_monic r).mul (cyclotomic.monic _ _)

theorem Frame.guard_flip (s : Frame) (r : ℕ) :
    (s.guard r).reverse = C ((-1:ℤ)^r)*s.guard r := by
  have g : (phi s.Q).reverse = phi s.Q := flip_factor (v:=s.endTag) s.pr
  rw [Frame.guard,reverse_mul_of_domain,g,s.flip,mul_assoc]

theorem Frame.guard_div (s : Frame) (a : s.beginning r ∣ F) (b : phi s.Q ∣ F) :
    s.guard r ∣ F := by
  obtain ⟨G,rfl⟩ := a
  obtain ⟨k,odd,⟨T,eq⟩⟩ := s.odd_payment r
  have z := Complex.isPrimitiveRoot_exp _ s.qpos.ne'
  rw [point s.qpos z,map_sub,sub_eq_zero,aeval_C,map_mul] at eq
  have e : (k:ℂ) ≠ 0 := by exact_mod_cast odd.pos.ne'
  rw [point s.qpos z,map_mul] at b
  refine mul_dvd_mul_left _ ?_
  rw [point s.qpos z]
  exact (mul_eq_zero.mp b).resolve_left (by intro h; rw [h,zero_mul] at eq; exact e (by simpa using eq))

end
end Shortest.Frequency
