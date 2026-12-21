import Reflection.Words

open Finset
namespace Reflection

def sites (n q i : ℕ) := (range n).filter fun j => j % q = i

def weight (n q : ℕ) (f : ℕ → ℤ) (i : ℕ) := ∑ j ∈ sites n q i, f j

variable {n q i j u b : ℕ} {a : ℤ} {f : ℕ → ℤ}

theorem mem_sites : j ∈ sites n q i ↔ j < n ∧ j % q = i := by
  simp only [sites, mem_filter, mem_range]

theorem first_period (hb : b ≤ q) (i : ℕ) :
    (sites b q i).card = if i < b then 1 else 0 := by
  rw [sites, card_filter]
  have z : ∀ j ∈ range b, (if j%q = i then 1 else 0 : ℕ) = if j = i then 1 else 0 := by
    intro j hj
    rw [Nat.mod_eq_of_lt (lt_of_lt_of_le (mem_range.mp hj) hb)]
  rw [sum_congr rfl z, sum_ite_eq' (range b) i (fun _ => 1)]
  simp only [mem_range]

theorem count_periods (hb : b ≤ q) (hi : i < q) (a : ℕ) :
    (sites (b + q*a) q i).card = (if i < b then 1 else 0) + a := by
  induction a with
  | zero => simpa using first_period hb i
  | succ a ih =>
    have step : (sites (q + (b + q*a)) q i).card =
        (sites q q i).card + (sites (b + q*a) q i).card := by
      simp only [sites, card_filter, sum_range_add, Nat.add_mod_left]
    rw [show b + q*(a+1) = q + (b+q*a) by ring, step, first_period le_rfl,
      if_pos hi, ih]
    omega

theorem Signs.bound (h : Signs n f) (q i : ℕ) :
    |weight n q f i| ≤ ((sites n q i).card : ℤ) := by
  refine (abs_sum_le_sum_abs f _).trans ?_
  have e : ∀ j ∈ sites n q i, |f j| = 1 := by
    intro j hj
    rcases h j (mem_sites.mp hj).1 with hj|hj <;> simp [hj]
  rw [sum_congr rfl e, sum_const, nsmul_eq_mul, mul_one]

theorem Signs.residue (h : Signs n f) (q i : ℕ) :
    (weight n q f i : ZMod 2) = ((sites n q i).card : ZMod 2) := by
  have e : ∀ j ∈ sites n q i, (f j : ZMod 2) = 1 := by
    intro j hj
    rcases h j (mem_sites.mp hj).1 with hj|hj
    · simp [hj]
    · rw [hj, Int.cast_neg, Int.cast_one]
      decide
  rw [weight, Int.cast_sum, sum_congr rfl e, sum_const, nsmul_eq_mul, mul_one]

theorem in_mate (hu : u < q) (h : n ≡ u+i+1 [MOD q]) (hj : j ∈ sites n q i) :
    turn n j ∈ sites n q u := by
  obtain ⟨len,modj⟩ := mem_sites.mp hj
  have mj : j ≡ i [MOD q] := modj.trans (Nat.mod_eq_of_lt
    (by rw [← modj]; exact Nat.mod_lt _ (by omega))).symm
  have e : turn n j+j+1 ≡ u+i+1 [MOD q] := by rwa [turn_sum len]
  have hit := Nat.ModEq.add_right_cancel mj
    (Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) e)
  exact mem_sites.mpr ⟨turn_lt len, (show turn n j % q = u % q from hit).trans
    (Nat.mod_eq_of_lt hu)⟩

theorem Signed.weights (sig : Signed n a f) (hi : i < q) (hu : u < q)
    (h : n ≡ u+i+1 [MOD q]) :
    weight n q f u = a * weight n q f i := by
  have g : n ≡ i+u+1 [MOD q] := by rwa [Nat.add_comm i u]
  rw [weight, weight, mul_sum]
  symm
  apply sum_bij' (fun j _ => turn n j) (fun j _ => turn n j)
  · exact fun _ hj => in_mate hu h hj
  · exact fun _ hj => in_mate hi g hj
  · exact fun _ hj => turn_turn (mem_sites.mp hj).1
  · exact fun _ hj => turn_turn (mem_sites.mp hj).1
  · exact fun j hj => (sig j (mem_sites.mp hj).1).symm

end Reflection
