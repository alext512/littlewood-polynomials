import Reflection.Pivots
import Reflection.PowerSum

open Finset
namespace Reflection

/-- Raw integer class sums at moment d and period 3l. -/
def jet (n l : ℕ) (f : ℕ → ℤ) (d : ℕ) :=
  weight n (3*l) (fun j => f j * (j : ℤ)^d)

/-- Lower primitive projections vanish. This allows different discarded
constants for different triples and different moments. -/
def Lower (n l : ℕ) (f : ℕ → ℤ) :=
  ∀ d < 2, ∀ i < l, basis l (jet n l f d) i = 0

def star (n : ℕ) (f : ℕ → ℤ) (i : ℕ) := -f (turn n i)

variable {n l i d : ℕ} {f g : ℕ → ℤ}

theorem jet_add (n l : ℕ) (f g : ℕ → ℤ) (d : ℕ) :
    jet n l (fun i => f i + g i) d = fun i => jet n l f d i + jet n l g d i := by
  funext i
  simp only [jet,weight,add_mul,sum_add_distrib]

theorem jet_congr (h : ∀ i < n, f i = g i) (l d : ℕ) :
    jet n l f d = jet n l g d := by
  funext i
  unfold jet weight
  apply sum_congr rfl
  intro j hj
  dsimp only
  rw [h _ (mem_sites.mp hj).1]

theorem turn_weight (hn : 3*l ∣ n) (hi : i < 3*l) (f : ℕ → ℤ) :
    weight n (3*l) (fun j => f (turn n j)) i = weight n (3*l) f (turn (3*l) i) := by
  have e : n ≡ turn (3*l) i + i + 1 [MOD 3*l] := by
    rw [turn_sum hi]
    exact (Nat.mod_eq_zero_of_dvd hn).trans (Nat.mod_self _).symm
  have g : n ≡ i + turn (3*l) i + 1 [MOD 3*l] := by rwa [Nat.add_comm i]
  apply sum_bij' (fun j _ => turn n j) (fun j _ => turn n j)
  · exact fun _ hj => in_mate (turn_lt hi) e hj
  · exact fun _ hj => in_mate hi g hj
  · exact fun _ hj => turn_turn (mem_sites.mp hj).1
  · exact fun _ hj => turn_turn (mem_sites.mp hj).1
  · exact fun _ _ => rfl

def movedRaw (n l : ℕ) (f : ℕ → ℤ) (j : ℕ) :=
  jet n l f 2 j - 2*((n:ℤ)-1)*jet n l f 1 j + ((n:ℤ)-1)^2 * jet n l f 0 j

theorem raw_expansion (hn : 3*l ∣ n) (hi : i < 3*l) (f : ℕ → ℤ) :
    jet n l (star n f) 2 i = reverseCycle l (movedRaw n l f) i := by
  let v (j : ℕ) := -(f j * ((n:ℤ)-1-j)^2)
  have e : jet n l (star n f) 2 i = weight n (3*l) (fun j => v (turn n j)) i := by
    unfold jet weight
    apply sum_congr rfl
    intro j hj
    dsimp only [star, v]
    rw [cast_turn (mem_sites.mp hj).1,sub_sub_cancel,neg_mul]
  rw [e, turn_weight hn hi, reverseCycle, movedRaw]
  simp only [jet,weight,mul_sum,← sum_sub_distrib,← sum_add_distrib,← sum_neg_distrib]
  exact sum_congr rfl fun j _ => by unfold v; ring

theorem moved_basis (low : Lower n l f) (hi : i < l) :
    basis l (movedRaw n l f) i = basis l (jet n l f 2) i := by
  have e0 := low 0 (by decide) i hi
  have e1 := low 1 (by decide) i hi
  simp only [basis,coords,Prod.ext_iff,Prod.fst_zero,Prod.snd_zero,sub_eq_zero] at e0 e1
  simp only [basis,coords,movedRaw,e0.1,e0.2,e1.1,e1.2]
  ext <;> simp only <;> ring

end Reflection
