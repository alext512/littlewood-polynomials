import XII.Lattice

/-! A one-column binary elimination step on the integer residue test after division by two. -/
namespace XII.Binary
open Finset Filter Polynomial Arithmetic
open scoped Topology
section

structure Rows (d : ℕ) where
  entry : Fin d → Fin d → ZMod 2
  rhs : Fin d → ZMod 2

variable {d : ℕ} {R : Rows d} {u : Fin d → ZMod 2} {i j p : Fin d}

def value (R : Rows d) (i : Fin d) (u : Fin d → ZMod 2) :=
  ∑ j : Fin d, R.entry i j * u j

def Solves (R : Rows d) (u : Fin d → ZMod 2) :=
  ∀ i, value R i u = R.rhs i

def Possible (R : Rows d) := ∃ u, Solves R u

/-- Eliminate a pivot of value one. The pivot row becomes zero. -/
def pivot (R : Rows d) (p j : Fin d) : Rows d :=
  ⟨fun i a => R.entry i a - R.entry i j * R.entry p a,
    fun i => R.rhs i - R.entry i j * R.rhs p⟩

theorem pivot_value (R : Rows d) (p j i : Fin d) (u : Fin d → ZMod 2) :
    value (pivot R p j) i u = value R i u - R.entry i j * value R p u := by
  simp only [value,pivot,sub_mul,sum_sub_distrib,mul_assoc,mul_sum]

def adjust (u : Fin d → ZMod 2) (j : Fin d) (v : ZMod 2) (i : Fin d) :=
  u i + if i=j then v else 0

theorem adjust_value (R : Rows d) (j i : Fin d) (u : Fin d → ZMod 2) (v : ZMod 2) :
    value R i (adjust u j v) = value R i u + R.entry i j * v := by
  simp [value,adjust,mul_add,sum_add_distrib,mul_ite]

theorem pivot_iff (R : Rows d) (p j : Fin d) :
    Possible (pivot R p j) ↔ Possible R := by
  constructor
  · rintro ⟨u,hu⟩
    refine ⟨adjust u j (R.rhs p-value R p u),fun i => ?_⟩
    have hh := hu i
    rw [pivot_value] at hh
    change value R i u - R.entry i j * value R p u =
      R.rhs i - R.entry i j * R.rhs p at hh
    rw [adjust_value]
    linear_combination hh
  rintro ⟨u,hu⟩
  refine ⟨u,fun i => ?_⟩
  rw [pivot_value,hu,hu]
  rfl

theorem bit (x : ZMod 2) : x = 0 ∨ x = 1 :=
  (show ∀ z : ZMod 2, z=0 ∨ z=1 by decide) x

def eligible (R : Rows d) (j : Fin d) := univ.filter (fun i => R.entry i j = 1)

def step (R : Rows d) (j : Fin d) :=
  if h : (eligible R j).Nonempty then pivot R ((eligible R j).min' h) j else R

theorem step_iff (R : Rows d) (j : Fin d) : Possible (step R j) ↔ Possible R := by
  unfold step
  split
  · exact pivot_iff _ _ _
  exact Iff.rfl

theorem step_zero (R : Rows d) (j i : Fin d) : (step R j).entry i j = 0 := by
  unfold step
  split_ifs with h
  · have hh := (mem_filter.mp (min'_mem _ h)).2
    simp only [pivot,hh,mul_one,sub_self]
  exact (bit _).resolve_right (fun he => h ⟨i,mem_filter.mpr ⟨mem_univ _,he⟩⟩)

theorem step_preserves (h : ∀ i, R.entry i j = 0) (a i : Fin d) : (step R a).entry i j = 0 := by
  unfold step
  split <;> simp only [pivot,h,mul_zero,sub_self]

end
end XII.Binary
