import Sw.SmallLow

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Little
open Sieve
set_option exponentiation.threshold 200000

open Reflection
variable {n d r k i : ℕ} {u f g : Word} {F : ℤ[X]} {a : ℤ}

theorem digits : 10^18417 ≤ small ∧ small < 10^18418 :=
  ⟨le_trans (by decide +kernel) smallProof.1,lt_of_le_of_lt smallProof.2.1 (by decide +kernel)⟩

theorem lengths_at (lo : 168779537 ≤ r) (hi : r ≤ H) :
    Requested r false small ∧ Requested r true (if Odd r then small else 2*small) ∧
    Least (Flexible r) small := by
  obtain ⟨neg,pos⟩ := high_minima.1 _ lo hi
  simp only [Nat.odd_iff]
  obtain ⟨f,s,o,p⟩ := all_orders (le_refl H)
  exact ⟨neg,pos,⟨⟨positive,f,s,o.1.lower hi,.inr (p (by decide))⟩,
    fun m h => by
      obtain ⟨a,u,w,t,_⟩ := h
      exact (lower_small lo a w t).1⟩⟩

theorem count_even :
    ((Icc 168779537 H).filter Even).card = 1093 := by
  let f (i : ℕ) := 168779538 + 2*i
  have g : Set.InjOn f (range 1093) := by
    intro i _ j _ e
    unfold f at e
    omega
  have e : (Icc 168779537 H).filter Even = (range 1093).image f := by
    ext i
    simp only [mem_filter,mem_Icc,Nat.even_iff,mem_image,mem_range,f,H]
    constructor
    · intro t
      exact ⟨(i-168779538)/2,by omega,by omega⟩
    rintro ⟨j,h,rfl⟩
    omega
  rw [e,card_image_of_injOn g,card_range]

theorem smaller :
    (∀ r, 168779537 ≤ r → r ≤ H →
      Requested r false small ∧ Requested r true (if Odd r then small else 2*small) ∧
      Least (Flexible r) small) ∧
    Reflection.Maximum small H ∧
    (∀ r, r ≤ H → ∃ f, Signs small f ∧ Exact small r f ∧ (Odd r → Signed small (-1) f)) ∧
    (∀ f, Signs small f → Vanishes small 168779537 f → ¬Palindrome small f) ∧
    (Icc 168779537 H).card = 2187 ∧ ((Icc 168779537 H).filter Even).card = 1093 ∧
    10^18417 ≤ small ∧ small < 10^18418 :=
  ⟨fun _ => lengths_at,high_minima.2,fun _ => all_orders,fun f a b => (small_exclusions f a b).1,
    by rw [Nat.card_Icc]; decide,count_even,digits⟩

end Little

end
end Shortest.Frequency
