import Sw.Prescribe

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Grid31 Sieve Reflection
set_option exponentiation.threshold 6000000

variable {h n i s ρ r : ℕ} {σ : ℤ} {z f u : Word} {a b : Bool} {E : Finset ℕ}

theorem insist (size : 2^302 ≤ n) :
    ∃ E u, Requests n E u ∧ ∀ f, Follows E u f → ¬EitherSign n f := by
  let E : Finset ℕ := {0,1,n-1,n-2}
  let u : Word := fun i => if i=n-2 then -1 else 1
  have b : 4 ≤ n := by omega
  have p : Requests n E u := by
    refine ⟨?_,?_,?_⟩
    · intro i hi
      simp only [E,mem_insert,mem_singleton] at hi
      rw [mem_range]
      omega
    · intro i _
      unfold u
      split <;> simp
    · have h : E.card ≤ 4 := by
        unfold E
        refine le_trans (card_insert_le ..) (Nat.succ_le_succ ?_)
        refine le_trans (card_insert_le ..) (Nat.succ_le_succ ?_)
        exact (card_insert_le ..).trans (by simp)
      omega
  refine ⟨E,u,p,?_⟩
  intro f hf g
  have a : f 0 = 1 := (hf _ (by simp [E])).trans (if_neg (by omega))
  have d : f 1 = 1 := (hf _ (by simp [E])).trans (if_neg (by omega))
  rcases g with t|t
  · have c : f (n-2) = -1 := (hf _ (by simp [E])).trans (if_pos rfl)
    have x := t 1 (by omega)
    rw [show turn n 1 = n-2 by unfold turn; omega,c,d] at x
    norm_num at x
  have c : f (n-1) = 1 := (hf _ (by simp [E])).trans (if_neg (by omega))
  have x := t 0 (by omega)
  rw [show turn n 0 = n-1 by unfold turn; omega,c,a] at x
  norm_num at x

theorem none_at (hp : 0 < h) (q : 0 < s) (st : s < 31) (l : ρ < 29791)
    (x : GridLine h) (e : s ≤ anyRate h) :
    ∃ f, Signs (h*large) f ∧ Exact (h*large) (wide_order s ρ) f ∧
        ¬EitherSign (h*large) f := by
  have size := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (by decide : 302 ≤ 5703028)).trans (large_binary.trans (positive_length hp).1)
  obtain ⟨E,u,p,y⟩ := insist size
  obtain ⟨f,t,o,v,_⟩ := sparse_at (b:=false) hp q st l x e p (by simp)
  exact ⟨f,t,o,y _ v⟩

theorem two_limit {N : ℕ} (a : Requested r false n) (b : Requested r true N) :
    N ≤ 2*n := b.2.2 _ a.2.1.double

theorem position_range {r : ℕ} :
    (1028811986701 ≤ r ∧ r ≤ 1028812880430) ↔
      ∃ s ρ, 0 < s ∧ s < 31 ∧ ρ < 29791 ∧ r = wide_order s ρ := by
  constructor
  · intro l
    refine ⟨(r-1028811986701)/29791+1,(r-1028811986701)%29791,by omega,by omega,
      by omega,?_⟩
    unfold wide_order
    omega
  rintro ⟨s,ρ,q,st,j,rfl⟩
  exact order_range q st j

end
end Shortest.Frequency
