import Reflection.Lengths
import Reflection.Obstruction

namespace Reflection

/-- The arithmetic implication from (15) is needed only at length N. -/
def LowLaw (N m D lo : ℕ) :=
  ∀ f, Signs N f → Vanishes N lo f → RowLaws m D (weight N (3*m) f)

def HighLaw (N m D H : ℕ) :=
  ∀ f, Signs N f → Vanishes N (H+1) f → Differences m D (weight N (3*m) f)

def Maximum (N H : ℕ) :=
  (∃ f, Signs N f ∧ Exact N H f) ∧ ∀ r f, Signs N f → Vanishes N r f → r ≤ H

variable {N m D lo r H : ℕ}

theorem even_excluded (g : Layout N m D) (a : LowLaw N m D lo)
    (lr : lo ≤ r) (even : Even r) : ¬Possible r false true N := by
  rintro ⟨_,f,s,o,_,rfl'⟩
  have law := a f s (o.lower lr)
  exact (obstruction g s law).2.1 ((prescribed_even even).mp (rfl' rfl))

theorem at_request (g : Layout N m D) (a : LowLaw N m D lo)
    (c : Compulsory N lo) (lr : lo ≤ r) (hit : Supplied N r) : Four N r := by
  have len := g.length_pos
  have free := hit.free len
  refine ⟨least_pair free (fun _ x => c.lower lr x), ?_⟩
  split
  next modr =>
    have odd : Odd r := ⟨r/2, by omega⟩
    exact least_pair (hit.odd len odd) (fun _ x => c.lower lr x)
  next modr =>
    have even : Even r := ⟨r/2, by omega⟩
    refine least_pair free.double ?_
    intro n p
    by_contra! h
    have eq := c.short lr h p
    exact even_excluded g a lr even (eq ▸ p)

theorem maximum_order (g : Layout N m D) (a : LowLaw N m D lo)
    (b : HighLaw N m D H) (le : lo ≤ H) (hit : Supplied N H) : Maximum N H := by
  obtain ⟨w,s,ex,_⟩ := hit
  refine ⟨⟨w,s,ex⟩,?_⟩
  intro u f t o
  by_contra! hi
  have base := a f t (o.lower (le.trans hi.le))
  exact (obstruction g t base).2.2 (b f t (o.lower hi))

theorem interval (g : Layout N m D) (a : LowLaw N m D lo)
    (b : HighLaw N m D H) (c : Compulsory N lo) (le : lo ≤ H)
    (hit : ∀ r, lo ≤ r → r ≤ H → Supplied N r) :
    (∀ r, lo ≤ r → r ≤ H → Four N r) ∧ Maximum N H :=
  ⟨fun r lr rh => at_request g a c lr (hit r lr rh), maximum_order g a b le (hit H le le_rfl)⟩

end Reflection
