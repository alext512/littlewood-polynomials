import LocalXII.CanonicalD

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Resources
open SignReserve Schedule Compression Spec Cost
open scoped Classical
variable {ι : Type} {N a b c d n k w u v r J D q : ι → ℕ}

/-- A uniform exponent, also when the set of runs contains mathematical witnesses
    and oracle functions. The base includes 2 for the smallest instances. -/
def Poly (N f : ι → ℕ) := ∃ k : ℕ, ∀ i, f i ≤ (N i + 2)^k

theorem Poly.smaller (h : Poly N a) (le : ∀ i, b i ≤ a i) : Poly N b := by
  obtain ⟨e,g⟩ := h
  exact ⟨e,fun i => (le i).trans (g i)⟩

theorem field (h : ∀ i, a i ≤ N i) : Poly N a :=
  ⟨1,fun i => by rw [pow_one]; exact (h i).trans (Nat.le_add_right _ _)⟩

theorem fix (c : ℕ) : Poly N (fun _ => c) :=
  ⟨c,fun i => (Nat.lt_two_pow_self (n:=c)).le.trans (Nat.pow_le_pow_left (by omega) _)⟩

theorem Poly.raise (h : Poly N a) (t : ℕ) : Poly N fun i => a i ^ t := by
  obtain ⟨e,g⟩ := h
  exact ⟨e*t,fun i => by rw [pow_mul]; exact Nat.pow_le_pow_left (g i) _⟩

theorem Poly.times (h : Poly N a) (j : Poly N b) : Poly N fun i => a i * b i := by
  obtain ⟨e,g⟩ := h
  obtain ⟨f,r⟩ := j
  exact ⟨e+f,fun i => by rw [pow_add]; exact Nat.mul_le_mul (g i) (r i)⟩

theorem Poly.peak (h : Poly N a) (j : Poly N b) : Poly N fun i => max (a i) (b i) := by
  obtain ⟨e,g⟩ := h
  obtain ⟨f,r⟩ := j
  exact ⟨max e f,fun i => max_le ((g i).trans (Nat.pow_le_pow_right (by omega) (le_max_left _ _)))
    ((r i).trans (Nat.pow_le_pow_right (by omega) (le_max_right _ _)))⟩

theorem Poly.plus (h : Poly N a) (j : Poly N b) : Poly N fun i => a i + b i :=
  ((fix 2).times (h.peak j)).smaller fun i => by omega

theorem Poly.log (h : Poly N a) : Poly N fun i => Nat.log 2 (a i) :=
  h.smaller fun _ => Nat.log_le_self _ _

theorem Poly.length (h : Poly N a) : Poly N fun i => digits (a i) :=
  ((fix 2).times h).log.plus (fix 1)

def HasLength (N f : ι → ℕ) := Poly N fun i => digits (f i)

theorem doubled (m : ℕ) : digits (2*m) ≤ digits m + 1 := by
  rcases m.eq_zero_or_pos with e|p
  · simp [e,digits]
  unfold digits
  rw [Nat.mul_comm 2 (2*m),Nat.log_mul_base (by decide : 1 < 2) (by omega : 2*m ≠ 0)]
  
theorem HasLength.twice (h : HasLength N n) : HasLength N fun i => 2*n i :=
  (Poly.plus h (fix 1)).smaller fun _ => doubled _

theorem Poly.table (h : Poly N a) (k : HasLength N b) :
    Poly N (fun i => mapBits (a i) (b i)) :=
  (h.plus (fix 1)).times k

theorem Poly.minor (h : Poly N a) (j : Poly N b) :
    Poly N fun i => minorBits (a i) (b i) := (h.plus j).times h

end Resources

end
end LocalXII
