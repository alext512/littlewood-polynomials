import Nine.Parities

namespace Nine
open Finset

/-! The eighteen parameter triples and the costs in §10. -/

def params : Remainder → Column → Triple :=
  ![![![-1,0,2], ![0,0,1], ![-1,0,-1]],
    ![![-1,-2,0], ![0,0,1], ![-1,0,1]],
    ![![-1,-2,0], ![2,0,1], ![-1,0,1]],
    ![![-1,0,0], ![0,-2,-1], ![-1,0,-3]],
    ![![-3,2,-2], ![0,2,1], ![-3,2,1]],
    ![![1,-2,2], ![-2,-2,-1], ![1,-2,-1]]]

def C : Remainder → Column → ℤ :=
  ![![1, 0, 1],
    ![2, 2, 2],
    ![1, 4, 1],
    ![0, 3, 3],
    ![3, 0, 3],
    ![6, 3, 3]]

def D : Column → ℤ := ![6,0,6]
def worst : Remainder → ℤ := ![1,2,4,3,3,6]

def adjust (r : Remainder) (p : Triple) : Vec :=
  let a := p 1
  let b := p 2
  let x := if oddRow r then 3*p 0 else p 0
  let s := sgn r
  let u := 2*a-b
  let v := 2*b-a
  let w := -a-b
  ![-x-s*x,u,s*w,x,v,s*v,s*x,w,s*u]

def row (r : Remainder) (c : Column) := adjust r (params r c)

def corr (r : Remainder) (v : Vec) : ℤ :=
  if oddRow r then
    max (max (max (v 1) (v 4)) (v 7)) (max (max (-v 8) (-v 5)) (-v 2))
  else max (max (-v 0) (-v 3)) (-v 6)

def relevant (r : Remainder) : Prop := r = 1 ∨ r = 3
instance (r : Remainder) : Decidable (relevant r) := by unfold relevant; infer_instance

theorem adjust_flat (r : Remainder) (p : Triple) : Flat (adjust r p) := by
  rw [flat_iff]
  simp [adjust]
  exact ⟨by ring,by ring,by ring⟩

theorem row_flat (r : Remainder) (c : Column) : Flat (row r c) := adjust_flat r (params r c)

theorem relevant_odd {r : Remainder} (h : relevant r) : oddRow r := by
  rcases h with rfl|rfl <;> decide

theorem small_cost : ∀ r c, 0 ≤ C r c ∧ C r c ≤ worst r ∧ worst r ≤ 6 := by decide +kernel

theorem central_cost : ∀ c, 0 ≤ D c ∧ D c ≤ 6 := by decide +kernel

theorem table_costs : ∀ r c, corr r (row r c) = C r c ∧
    (relevant r → central (row r c) = D c) := by decide +kernel

theorem small_row : ∀ r c i, |row r c i| ≤ 6 := by decide +kernel

theorem row_reflect : ∀ r c i, row r c (-i) = sgn r * row r c i := by decide +kernel

theorem band_reflect : ∀ r i, band r (-i) = sgn r * band r i := by decide +kernel

theorem row_parity : ∀ r c i, (band r i + row r c i)%2 = wanted (res (2^c.val)) i ∧
    (band r i + row r c i)%2 = wanted (-res (2^c.val)) i := by decide +kernel

end Nine
