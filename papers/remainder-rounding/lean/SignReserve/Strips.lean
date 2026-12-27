import SignReserve.Column
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Abel

namespace SignReserve
open Finset

/-- An LP interface on integer input. Feasible inputs ask for floors of the
coordinates of any one simultaneous solution. -/
abbrev FloorFn (m : ℕ) (ι : Type) := (ι → ZV m) → ZV m → ℕ → ι → ℤ

variable {m : ℕ} {ι : Type} [Fintype ι]

def stripPoint (A : ι → ZV m) (y : ZV m) (b : ℕ) (x : ι → ℝ) :=
  ∀ j, |(y j:ℝ) - ∑ i, x i * (A i j:ℝ)| ≤ b

def IsFloor (P : FloorFn m ι) :=
  ∀ (A : ι → ZV m) (y : ZV m) (b : ℕ), (∃ x, stripPoint A y b x) →
    ∃ x, stripPoint A y b x ∧ ∀ i, P A y b i = ⌊x i⌋

theorem floor_exists (m : ℕ) (ι : Type) [Fintype ι] : ∃ P : FloorFn m ι, IsFloor P := by
  classical
  let Q (A : ι → ZV m) (y : ZV m) (b : ℕ) :=
    if e : ∃ x, stripPoint A y b x then fun i => ⌊e.choose i⌋ else 0
  exact ⟨Q,fun A y b e => ⟨e.choose,e.choose_spec,fun i => by simp only [Q,dif_pos e]⟩⟩

def shrink (P : FloorFn m ι) (A : ι → ZV m) (y : ZV m) (b : ℕ) : ZV m :=
  y - ∑ i, P A y b i • A i

theorem shrink_cap {P : FloorFn m ι} (hp : IsFloor P) {A : ι → ZV m} {y : ZV m} {b : ℕ}
    (unit : ∀ i j, |(A i j:ℝ)| ≤ 1) (feas : ∃ x, stripPoint A y b x) (j : Fin m) :
    |shrink P A y b j| ≤ ((b+Fintype.card ι:ℕ):ℤ) := by
  obtain ⟨x,ok,eq⟩ := hp A y b feas
  have total : |∑ i, (x i - (P A y b i:ℝ)) * (A i j:ℝ)| ≤ Fintype.card ι := by
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _ : ι, (1:ℝ) := by
        apply sum_le_sum
        intro i _
        rw [abs_mul,eq,abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
        exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [Int.lt_floor_add_one (x i)])).trans
          (unit i j)
      _ = _ := by simp
  have e : (shrink P A y b j:ℝ) =
      ((y j:ℝ) - ∑ i, x i * (A i j:ℝ)) + ∑ i, (x i - (P A y b i:ℝ)) * (A i j:ℝ) := by
    simp only [shrink,Pi.sub_apply,sum_apply,Pi.smul_apply,smul_eq_mul,Int.cast_sub,
      Int.cast_sum,Int.cast_mul,sub_mul,sum_sub_distrib]
    abel
  have h : |(shrink P A y b j:ℝ)| ≤ (b:ℝ) + Fintype.card ι := by
    rw [e]
    exact (abs_add _ _).trans (add_le_add (ok j) total)
  exact_mod_cast h

end SignReserve
