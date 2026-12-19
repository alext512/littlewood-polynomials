import Mathlib.Data.Nat.Choose.Basic

namespace Obstruction

/-! Enumerate c-element subsets of [0,n) with sum t, largest first.
The bounds on the sum are proved separately. The computation can be
checked using just the Lean kernel on natural numbers and lists. -/

namespace Search

def gen : ℕ → ℕ → ℕ → List (List ℕ)
| 0, c, t => if c = 0 ∧ t = 0 then [[]] else []
| n+1, c, t =>
  if n+1 < c ∨ t < c*(c-1)/2 ∨ (n+1)*c < t+c*(c+1)/2 then []
  else if c = 0 ∨ t < n then gen n c t
  else gen n c t ++ (gen n (c-1) (t-n)).map (n :: ·)

def total (t : ℕ) (xs : List ℕ) := (xs.map (fun j => j.choose t)).sum
def check (t : ℕ) (xs : List ℕ) := decide ((2*total t xs)%29 = (18:ℕ).choose (t+1) % 29)

def one := gen 18 9 62 ++ gen 18 9 91
def two := one.filter (check 2)
def three := two.filter (check 3)
def four := three.filter (check 4)

def A : List ℕ := [15,14,13,8,6,3,2,1,0]
def B : List ℕ := [13,12,10,8,7,6,5,1,0]
def Ac : List ℕ := [17,16,12,11,10,9,7,5,4]
def Bc : List ℕ := [17,16,15,14,11,9,4,3,2]

end Search

end Obstruction
