import Block14.Rows

namespace Block14

/-- The block displayed in (58). -/
def seed : Word := entries
  [1,-1,-3,-3,1,-1,-3,3,1,3,3,1,3,1,3,-3,
    1,-3,1,-3,-2,-2,2,0,0,2,-4,0,2,-2,2]

def plus : Word := entries
  [-3,-3,-3,-3,-3,-3,-4,-2,0,0,2,2,0,0,2,2,
    4,2,2,2,4,2,2,0,0,2,2,0,0,-2,-4]

def minus : Word := entries
  [-5,1,-1,1,-1,5,4,4,0,2,2,0,4,-2,-2,0,
    -4,-4,0,4,4,0,2,2,-4,0,-2,-2,0,-4,-4]

theorem three : Pass 20 4 seed :=
  checked_pass (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem leading :
    moment 14 seed % 31 = 2 := by
  have q : tot (fun i => (bin i 14 : ℤ)*seed i) 31 % 31 = 2 := by decide +kernel
  simpa only [tot_eq,bin_eq,moment] using q

theorem four_plus : Pass 6 5 plus ∧ Reflects 6 1 plus :=
  ⟨checked_pass (by decide +kernel) (by decide +kernel) (by decide +kernel),
    checked_reflects (by decide +kernel)⟩

theorem four_minus : Pass 6 5 minus ∧ Reflects 6 (-1) minus :=
  ⟨checked_pass (by decide +kernel) (by decide +kernel) (by decide +kernel),
    checked_reflects (by decide +kernel)⟩

/-- Diagnostic blocks for which modular balance alone is insufficient. -/
def low : Word := entries
  [-3,-3,-3,-3,-3,-1,-3,-1,1,3,3,1,-1,-3,-1,-3,
    -3,-3,-3,-3,-2,-2,-2,-4,-4,-2,-4,-4,-2,-2,-2]

def high : Word := entries
  [3,3,3,3,3,1,3,1,-1,-3,-3,-1,1,3,1,3,
    3,3,3,3,2,2,2,4,4,2,4,4,2,2,2]

theorem low_case : Modular 20 4 low ∧ Reflects 20 1 low ∧ tot low 31 = -62 :=
  ⟨checked (by decide +kernel) (by decide +kernel),
    checked_reflects (by decide +kernel), by decide +kernel⟩

theorem high_case : Modular 20 4 high ∧ Reflects 20 1 high ∧ tot high 31 = 62 :=
  ⟨checked (by decide +kernel) (by decide +kernel),
    checked_reflects (by decide +kernel), by decide +kernel⟩

end Block14
