import Sw.SmallRest

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Little
open Sieve
set_option exponentiation.threshold 200000

variable {v w : Tag} {n i j r d k b t : ℕ} {F G A B Y : ℤ[X]} {a c : ℤ}

open Rays
variable {f g x y : Word} {z : ℤ}
structure Bounded (F : ℤ[X]) (y : Word) : Prop where
  period : Wraps m y
  balance : ZeroSum 3 l y
  bound : ∀ i, |y i| ≤ 18
  target : phi m ∣ C C₀ * poly m y - C 3*F

def stripe (x y : Word) (i : ℕ) :=
  if i < l then 2*x i-y i else if i < 2*l then 2*y (i-l)-x (i-l)
  else -(x (i-2*l)+y (i-2*l))

theorem stripe_eq (x y : Word) (hi : i < l) :
    rolled m (stripe x y) i = 2*x i-y i ∧
    rolled m (stripe x y) (i+l) = 2*y i-x i ∧
    rolled m (stripe x y) (i+2*l) = -(x i+y i) := by
  have a : i < m := by unfold l m at *; omega
  have b : i+l < m := by unfold l m at *; omega
  have c : i+2*l < m := by unfold l m at *; omega
  simp only [rolled,Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b,Nat.mod_eq_of_lt c,
    stripe,if_pos hi,if_neg (by omega : ¬ i+l < l),if_pos (by omega : i+l < 2*l),
    if_neg (by omega : ¬ i+2*l < l),if_neg (by omega : ¬ i+2*l < 2*l),
    Nat.add_sub_cancel,and_self]

theorem stripe_bound (h : ∀ i < l, Near (x i) (y i)) (j : ℕ) :
    |rolled m (stripe x y) j| ≤ 18 := by
  let i := j%m
  have p := Nat.mod_lt j (by decide : 0 < m)
  change |stripe x y i| ≤ 18
  have z : i < m := p
  rw [stripe,abs_le]
  split
  next v => have := h i v; unfold Near at *; omega
  next v =>
    split
    next t =>
      have := h (i-l) (by omega)
      unfold Near at *
      omega
    next t =>
      have := h (i-2*l) (by unfold l m at *; omega)
      unfold Near at *
      omega

theorem make_stripe (u : ∀ i < l, Good F i) : ∃ y, Bounded F y := by
  have h (i : ℕ) : ∃ a b : ℤ, i < l → fst F i = C₀*a ∧ snd F i = C₀*b ∧ Near a b := by
    by_cases v : i < l
    · obtain ⟨a,b,t⟩ := u i v
      exact ⟨a,b,fun _ => t⟩
    exact ⟨0,0,fun c => (v c).elim⟩
  choose x y p using h
  have per := roll_period m (stripe x y)
  refine ⟨_,per,?_,stripe_bound (fun i hi => (p i hi).2.2),?_⟩
  · apply Wraps.no_average (show Wraps (3*l) _ from per) _ (by decide)
    intro i hi
    have e := stripe_eq x y hi
    simp only [sum_range_succ,sum_range_zero,mul_zero,zero_add,mul_one,
      Nat.add_comm l i,show l*2+i=i+2*l by omega,e.1,e.2.1,e.2.2]
    ring
  apply same.mpr
  intro i hi
  obtain ⟨a,b,_⟩ := p i hi
  obtain ⟨c,d,e⟩ := stripe_eq x y hi
  have r : i < m := by unfold l m at *; omega
  have s : i+l < m := by unfold l m at *; omega
  have t : i+2*l < m := by unfold l m at *; omega
  have j (c : ℤ) (P : ℤ[X]) : fst (C c*P) i = c*fst P i ∧ snd (C c*P) i = c*snd P i := by
    simp only [fst,snd,scalar_slot,mul_sub,and_self]
  rw [(j _ _).1,(j _ _).2,(j _ F).1,(j _ F).2,a,b]
  simp only [fst,snd,direct_slot _ r,direct_slot _ s,direct_slot _ t,c,d,e]
  constructor <;> ring

end Little

end
end Shortest.Frequency
