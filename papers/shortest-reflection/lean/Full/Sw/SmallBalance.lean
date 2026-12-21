import Sw.SmallRound

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Little
open Sieve
set_option exponentiation.threshold 200000

variable {v w : Tag} {n i j r d k b t : ℕ} {F G A B Y : ℤ[X]} {a c : ℤ}

open Rays

variable {f g x y : Word} {z : ℤ}

def Good (F : ℤ[X]) (i : ℕ) :=
  ∃ a b : ℤ, fst F i = C₀*a ∧ snd F i = C₀*b ∧ Near a b

def LowHalf (f g : Word) (z : ℤ) (x y : Word) :=
  ∀ i ≤ 364, Near (f i+12*z+18*forward x i) (g i+6*z+18*forward y i)

theorem low_adjust (f g : Word) (mid : f 364 = 2*g 364) :
    ∃ z x y, LowHalf f g z x y := by
  let z := -((g 364+3)/6)
  choose x y p using fun i => reduce_pair (f i+12*z) (g i+6*z)
  refine ⟨z,x,y,?_⟩
  intro i hi
  rcases Nat.eq_or_lt_of_le hi with rfl|u
  · have a : -3 ≤ g 364 + 6*z ∧ g 364 + 6*z ≤ 2 := by unfold z; omega
    rw [forward,forward,if_neg (by decide),if_neg (by decide)]
    unfold Near
    omega
  rw [forward,forward,if_pos u,if_pos u]
  exact p i

theorem Good.mate (h : Good F i) (e : fst F j=fst F i ∧ snd F j=fst F i-snd F i) :
    Good F j := by
  obtain ⟨a,b,u,v,t⟩ := h
  refine ⟨a,a-b,e.1.trans u,?_,t.mate⟩
  rw [e.2,u,v,mul_sub]

theorem Good.complete (h : ∀ i ≤ 364, Good F i) (a : F.natDegree ≤ n)
    (b : m ∣ n+1) (c : m ≤ n+1) (sym : F = -reflect n F) : ∀ i < l, Good F i := by
  intro i hi
  rcases le_or_gt i 364 with u|u
  · exact h i u
  have t := reverse_pair a b c hi
  rw [←sym] at t
  exact (h (rev i) (by unfold rev l; omega)).mate t

theorem initial_pair (h : R ∣ F) (a : F.natDegree ≤ n)
    (b : m ∣ n+1) (c : m ≤ n+1) (sym : F = -reflect n F) :
    ∃ f g : Word, f 364 = 2*g 364 ∧
      ∀ i < l, fst F i = C₀*f i ∧ snd F i = C₀*g i := by
  obtain ⟨T,hT⟩ := normalized.2.right h
  have z (i : ℕ) (u : i < l) :
      fst F i = C₀*fst T i ∧ snd F i = C₀*snd T i := by
    obtain ⟨e,g⟩ := same.mp hT i u
    rw [e,g]
    simp only [fst,snd,scalar_slot,mul_sub,and_self]
  refine ⟨_,_,?_,z⟩
  have t := (reverse_pair a b c (by decide : 364 < l)).2
  rw [←sym,show rev 364=364 by rfl,(z _ (by decide)).1,(z _ (by decide)).2,←mul_sub] at t
  have w : C₀≠0 := pow_ne_zero _ (by decide)
  have := mul_left_cancel₀ w t
  omega

end Little

end
end Shortest.Frequency
