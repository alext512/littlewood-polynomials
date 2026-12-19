import Nine.Maxima

namespace Nine
open Finset

/-! The two cost scales in the notation of the threshold formulas. -/

def leading (k : ℕ) : ℤ :=
  if k%2 = 1 then 3^(k/2+1) else 2*3^(k/2)
def firstFormula (k : ℕ) (a : ℤ) := leading k + 3*a*3^(k/6)
def massFormula (k : ℕ) (b : ℤ) := 2*(3:ℤ)^(k/2) + (3:ℤ)^(k/6-1)*b
def idx (k : ℕ) : Remainder := ⟨k%6,by omega⟩
def steps (k : ℕ) := k/6-1

theorem parsed {k : ℕ} (h : 6 ≤ k) : order (steps k) (idx k) = k := by
  unfold order steps idx
  simp only
  omega

theorem first_expanded (g : ℕ) (r : Remainder) (a : ℤ) :
    firstValue g r a = firstFormula (order g r) a := by
  have t : order g r/6 = g+1 := by unfold order; omega
  have s : order g r/2 = 3*g+2+r.val/2+1 := by unfold order; omega
  have d : order g r%2 = r.val%2 := by unfold order; omega
  have l : 9 * scale g r * height r = leading (order g r) := by
    rw [leading,height,d,s,show 9*scale g r = 3*(3*scale g r) by ring,scale_eq]
    unfold oddRow
    split
    · rename_i h
      rw [h,pow_succ (3:ℤ) (3*g+2+r.val/2+1)]
      ring
    · rename_i h
      rw [show r.val%2 = 0 by omega,add_zero,pow_succ]
      ring
  rw [firstValue,firstFormula,← l,t,power,pow_succ]
  ring

theorem mass_expanded (g : ℕ) {r : Remainder} (u : oddRow r) (b : ℤ) :
    massValue g r b = massFormula (order g r) b := by
  have t : order g r/6-1 = g := by unfold order; omega
  have s : order g r/2 = 3*g+2+r.val/2+r.val%2 := by unfold order; unfold oddRow at u; omega
  rw [massValue,massFormula,t,s,← scale_eq,power]
  ring

theorem mass_six {k : ℕ} (hk : 6 ≤ k) :
    massFormula k 6 = 2*(3:ℤ)^(k/2) + 2*3^(k/6) := by
  have e : (3:ℤ)^(k/6) = 3^(k/6-1)*3 := by
    rw [← pow_succ,show k/6-1+1 = k/6 by omega]
  rw [massFormula,e]
  ring

theorem powers_mod_six (a : ℕ) : 2^(a+1)%6 = 2 ∨ 2^(a+1)%6 = 4 := by
  induction a with
  | zero => decide
  | succ a ih =>
    rw [pow_succ 2 (a+1)]
    omega

theorem special_case {k : ℕ} (hk : 6 ≤ k) (e : ∃ a : ℕ, k+1 = 2^a) : relevant (idx k) := by
  obtain ⟨a,t⟩ := e
  cases a with
  | zero => simp at t; omega
  | succ a =>
    have u := powers_mod_six a
    rw [← t] at u
    rcases (by omega : k%6 = 1 ∨ k%6 = 3) with v|v
    · exact Or.inl (Fin.ext v)
    · exact Or.inr (Fin.ext v)

end Nine
