import Sw.SmallSlots

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Little
open Sieve
set_option exponentiation.threshold 200000

variable {v w : Tag} {n i j r d k b t : ℕ} {F G A B Y : ℤ[X]} {a c : ℤ}

open Rays

def rev (i : ℕ) := l-1-i
theorem rev_lt (i : ℕ) : rev i < l := by unfold rev l; omega
theorem invol (hi : i < l) : rev (rev i) = i := by unfold rev l at *; omega

theorem flip_index_small (hi : i < m) (p : m ∣ n+1) : (n-i)%m=m-1-i := by
  have a := Nat.mod_eq_zero_of_dvd p
  unfold m at *
  omega

theorem reverse_slot {q : ℕ} (a : F.natDegree ≤ n) (p : q ≤ n+1) (u : i < q) :
    slot q i (reflect n F) = slot q ((n-i)%q) F := by
  have eq := poly_restore (show F.natDegree < n+1 from Nat.lt_succ_of_le a)
  rw [←eq]
  simp only [poly,Obstruction.polynomial,sum_flip,map_sum,reflect_C_mul_X_pow,read_term]
  refine sum_congr rfl fun j hj => ?_
  have h : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
  simp only [revAt_le h,flip_index u h p]

theorem reverse_pair (a : F.natDegree ≤ n) (p : m ∣ n+1) (w : m ≤ n+1)
    (hi : i < l) :
    fst (-reflect n F) i = fst F (rev i) ∧
    snd (-reflect n F) i = fst F (rev i)-snd F (rev i) := by
  have t (j : ℕ) (u : j < m) : slot m j (reflect n F) = slot m (m-1-j) F := by
    rw [reverse_slot a w u,flip_index_small u p]
  have aa : i < m := by unfold m l at *; omega
  have bb : i+l < m := by unfold m l at *; omega
  have cc : i+2*l < m := by unfold m l at *; omega
  simp only [fst,snd,map_neg,t i aa,t _ bb,t _ cc,
    show m-1-i=rev i+2*l by unfold rev m l at *; omega,
    show m-1-(i+l)=rev i+l by unfold rev m l at *; omega,
    show m-1-(i+2*l)=rev i by unfold rev m l at *; omega]
  omega

theorem cross (hi : i < l) :
    fst J i=1 ∧ snd J i= -1 := by
  let z : Word := fun t => if t < l then 1 else 0
  have eq : layer l 1 = poly m z := by
    unfold poly Obstruction.polynomial
    rw [← sum_subset (range_mono (by decide : l ≤ m))]
    · exact sum_congr rfl fun k hk => by simp [z,mem_range.mp hk,layer]
    intro j _ hj
    rw [show z j=0 from if_neg (by simpa using hj),map_zero,zero_mul]
  have d : J = -((X^l-1)*poly m z) := by rw [J,eq,← neg_mul,neg_sub]
  have e (k : ℕ) (u : k < m) : slot m k J = z k - z ((k+2*l)%m) := by
    rw [d,map_neg,shift u,direct_slot z u,direct_slot z (Nat.mod_lt _ (by decide)),neg_sub]
  unfold fst snd
  rw [e _ (by unfold l m at *; omega), e (i+2*l) (by unfold l m at *; omega),
     e (i+l) (by unfold l m at *; omega)]
  unfold z
  split_ifs <;> unfold l m at * <;> omega

end Little

end
end Shortest.Frequency
