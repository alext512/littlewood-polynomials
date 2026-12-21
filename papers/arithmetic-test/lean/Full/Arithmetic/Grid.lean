import Arithmetic.Regularity

/-! Complete blocks of the short period. The last incomplete block
is charged explicitly. Sums are left unnormalized to avoid rounding
the length or changing the normalization in the support inequality. -/
namespace Arithmetic
open Finset Polynomial
noncomputable section

structure Grid (n T J : ℕ) : Prop where
  rows : 0 < T
  cols : 0 < J
  le : T*J ≤ n
  lt : n < T*J+J

def gridSum {R : Type} [AddCommMonoid R] (T J : ℕ) (u : ℕ → ℕ → R) :=
  ∑ t ∈ range T, ∑ j ∈ range J, u t j

abbrev Table := ℕ → ℕ → ℝ
def table (J : ℕ) (u : ℕ → ℝ) : Table := fun t j => u (t*J+j%J)
def slack (T J : ℕ) (v : Table) := gridSum T J fun i j => 1-|v i j|
def gridSignal (s : Finset ℕ) (Q : Amplitudes) (T : ℕ) (i j : ℕ) :=
  signal s Q (Margin.node T i) j
def value (s : Finset ℕ) (Q : Amplitudes) (T J : ℕ) (v : Table) :=
  gridSum T J fun i j => v i j * (gridSignal s Q T i j).re

variable {n T J i j : ℕ} {u : ℕ → ℝ} {a : ℝ} {R : Type} [AddCommMonoid R]

theorem grid_of_le (hJ : 0 < J) (hn : J ≤ n) : Grid n (n/J) J := by
  refine ⟨Nat.div_pos hn hJ,hJ,Nat.div_mul_le_self _ _,?_⟩
  have he := Nat.mod_add_div n J
  rw [mul_comm] at he
  have := Nat.mod_lt n hJ
  omega

theorem Grid.pos (h : Grid n T J) : 0 < n := (Nat.mul_pos h.rows h.cols).trans_le h.le

theorem Grid.slot (h : Grid n T J) (hi : i < T) (hj : j < J) : i*J+j < n := by
  have he := Nat.mul_le_mul_right J hi
  rw [Nat.succ_mul] at he
  exact lt_of_lt_of_le (by omega) h.le

theorem Grid.twice (h : Grid n T J) : n ≤ 2*(T*J) := by
  have hh : J ≤ T*J := Nat.le_mul_of_pos_left J h.rows
  have := h.lt
  omega

theorem Grid.table_bound (h : Grid n T J) (hu : ∀ j < n, |u j| ≤ a) (hi : i < T) (j : ℕ) :
    |table J u i j| ≤ a := hu _ (h.slot hi (Nat.mod_lt _ h.cols))

theorem table_at (u : ℕ → ℝ) (i : ℕ) (hj : j < J) : table J u i j = u (i*J+j) := by
  rw [table,Nat.mod_eq_of_lt hj]

theorem table_periodic (J : ℕ) (u : ℕ → ℝ) (i : ℕ) : Function.Periodic (table J u i) J :=
  fun j => by simp [table]

theorem grid_flat (T J : ℕ) (f : ℕ → R) :
    gridSum T J (fun i j => f (i*J+j)) = ∑ j ∈ range (T*J), f j := by
  unfold gridSum
  induction T with
  | zero => simp
  | succ T ih => rw [Finset.sum_range_succ,ih,Nat.succ_mul,sum_range_add]

theorem grid_const (T J : ℕ) (A : ℝ) :
    gridSum T J (fun _ _ => A) = (T:ℝ)*J*A := by simp [gridSum,mul_assoc]

theorem grid_congr {f g : ℕ → ℕ → R} (h : ∀ i < T, ∀ j < J, f i j = g i j) :
    gridSum T J f = gridSum T J g :=
  sum_congr rfl fun i hi => sum_congr rfl fun j hj => h i (mem_range.mp hi) j (mem_range.mp hj)

theorem grid_le {f g : Table} (h : ∀ i < T, ∀ j < J, f i j ≤ g i j) :
    gridSum T J f ≤ gridSum T J g :=
  sum_le_sum fun i hi => sum_le_sum fun j hj => h i (mem_range.mp hi) j (mem_range.mp hj)

theorem grid_add (T J : ℕ) (f g : ℕ → ℕ → R) :
    gridSum T J (fun i j => f i j + g i j) = gridSum T J f + gridSum T J g := by
  simp only [gridSum,sum_add_distrib]

theorem grid_sub (T J : ℕ) (f g : Table) :
    gridSum T J (fun i j => f i j - g i j) = gridSum T J f - gridSum T J g := by
  simp only [gridSum,sum_sub_distrib]

theorem grid_mul (T J : ℕ) (f : Table) (c : ℝ) :
    gridSum T J (fun i j => f i j*c) = gridSum T J f * c := by
  simp only [gridSum,sum_mul]

theorem mul_grid (T J : ℕ) (f : Table) (c : ℝ) :
    gridSum T J (fun i j => c*f i j) = c * gridSum T J f := by
  simp only [gridSum,mul_sum]

theorem Grid.close (h : Grid n T J) (hi : i < T) (hj : j < J) :
    |Margin.node T i - Margin.node n (i*J+j)| ≤ 2*J/(n:ℝ) := by
  have hn : (0:ℝ) < n := by exact_mod_cast h.pos
  have ht : (0:ℝ) < T := by exact_mod_cast h.rows
  have hu : (n:ℝ) < T*(J:ℝ)+J := by exact_mod_cast h.lt
  have hl : (T:ℝ)*J ≤ n := by exact_mod_cast h.le
  have hi' : (i:ℝ)+1 ≤ T := by exact_mod_cast hi
  have hj' : (j:ℝ)+1 ≤ J := by exact_mod_cast hj
  rw [Margin.node,Margin.node,Nat.cast_add,Nat.cast_mul]
  have ha := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (i:ℝ)+1)
  have hb := mul_le_mul_of_nonneg_left hu.le (by positivity : 0 ≤ (i:ℝ)+1)
  rw [abs_le]
  constructor <;> field_simp
  · rw [div_le_div_iff₀ hn (mul_pos ht hn),← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hn.le
    linarith [mul_nonneg ht.le (Nat.cast_nonneg (α := ℝ) J),
      mul_le_mul_of_nonneg_left hj' ht.le]
  · rw [div_le_div_iff₀ (mul_pos ht hn) hn,← mul_assoc (2*(J:ℝ))]
    apply mul_le_mul_of_nonneg_right _ hn.le
    linarith [mul_le_mul_of_nonneg_right hi' (Nat.cast_nonneg (α := ℝ) J),
      mul_nonneg ht.le (by positivity : 0 ≤ (j:ℝ)+1)]

end
end Arithmetic
