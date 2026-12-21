import Arithmetic.DecisionTest
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation
import Mathlib.Analysis.Convex.Topology

/-! Compact images of boxes. A separating functional is an explicit
certificate for the failure of the real system of a fixed class. -/
namespace Arithmetic.Body
open Finset
open scoped Classical
noncomputable section

abbrev Vector (d : ℕ) := Fin d → ℝ
abbrev Form (d : ℕ) := Vector d →L[ℝ] ℝ

variable {n d : ℕ}

def cube (n : ℕ) (c : ℝ) : Set (Vector n) := Set.Icc (fun _ => -c) (fun _ => c)
def output (A : Fin n → Vector d) (s : Finset (Fin n)) : Vector n →ₗ[ℝ] Vector d where
  toFun := fun x => ∑ j ∈ s, x j • A j
  map_add' := by
    intro x y
    simp only [Pi.add_apply,add_smul,sum_add_distrib]
  map_smul' := by
    intro r x
    simp only [Pi.smul_apply,smul_eq_mul,mul_smul,smul_sum,RingHom.id_apply]

def body (A : Fin n → Vector d) (s : Finset (Fin n)) (c : ℝ) :=
  output A s '' cube n c

def col (A : Fin n → Fin d → ℤ) (j : Fin n) : Vector d := fun i => A j i
def target (b : Fin d → ℤ) : Vector d := fun i => b i

variable {A : Fin n → Vector d} {s : Finset (Fin n)} {c : ℝ} {x : Vector n} {y : Vector d}

theorem mem_cube : x ∈ cube n c ↔ ∀ j, |x j| ≤ c :=
  ⟨fun h j => abs_le.mpr ⟨h.1 j,h.2 j⟩,
    fun h => ⟨fun j => (abs_le.mp (h j)).1,fun j => (abs_le.mp (h j)).2⟩⟩

theorem output_eq (A : Fin n → Vector d) (s : Finset (Fin n)) (x : Vector n) :
    output A s x = ∑ j ∈ s, x j • A j := rfl

theorem output_apply (A : Fin n → Vector d) (s : Finset (Fin n)) (x : Vector n) (i : Fin d) :
    output A s x i = ∑ j ∈ s, x j * A j i := by
  simp only [output_eq,sum_apply,Pi.smul_apply,smul_eq_mul]

theorem form_output (A : Fin n → Vector d) (s : Finset (Fin n)) (x : Vector n) (L : Form d) :
    L (output A s x) = ∑ j ∈ s, x j * L (A j) := by
  simp only [output_eq,map_sum,map_smul,smul_eq_mul]

theorem compact (A : Fin n → Vector d) (s : Finset (Fin n)) (c : ℝ) :
    IsCompact (body A s c) :=
  (show IsCompact (cube n c) from isCompact_Icc).image (output A s).continuous_of_finiteDimensional

theorem convex (A : Fin n → Vector d) (s : Finset (Fin n)) (c : ℝ) : Convex ℝ (body A s c) :=
  (show Convex ℝ (cube n c) from convex_Icc _ _).linear_image _

theorem realizes_iff (A : Fin n → Fin d → ℤ) (b : Fin d → ℤ) (u : ℚ) :
    (∃ x : Fin n → ℝ, LP.realizes A b u x) ↔ target b ∈ body (col A) univ u := by
  constructor
  · rintro ⟨x,hx,he⟩
    exact ⟨x,mem_cube.mpr hx,funext fun i => (output_apply _ _ _ i).trans (he i)⟩
  · rintro ⟨x,hx,he⟩
    exact ⟨x,mem_cube.mp hx,fun i => (output_apply _ _ _ i).symm.trans (congrFun he i)⟩

theorem separate (h : y ∉ body A s c) :
    ∃ (L : Form d) (v : ℝ), (∀ x ∈ cube n c, ∑ j ∈ s, x j * L (A j) < v) ∧ v < L y := by
  obtain ⟨L,v,hv,he⟩ := geometric_hahn_banach_closed_point (convex _ _ _) (compact _ _ _).isClosed h
  exact ⟨L,v,fun x hx => by rw [← form_output]; exact hv _ ⟨x,hx,rfl⟩,he⟩

def optimum (L : Form d) (A : Fin n → Vector d) (c : ℝ) : Vector n :=
  fun j => if 0 ≤ L (A j) then c else -c

theorem optimum_mem (L : Form d) (A : Fin n → Vector d) (hc : 0 ≤ c) :
    optimum L A c ∈ cube n c := by
  apply mem_cube.mpr
  intro j
  unfold optimum
  split <;> simp [abs_of_nonneg hc]

theorem optimum_value (L : Form d) (A : Fin n → Vector d) (s : Finset (Fin n)) (c : ℝ) :
    L (output A s (optimum L A c)) = c * ∑ j ∈ s, |L (A j)| := by
  rw [form_output,mul_sum]
  apply sum_congr rfl
  intro j _
  unfold optimum
  split_ifs with h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg (lt_of_not_ge h),mul_neg,neg_mul]

theorem support_le (hy : y ∈ body A s c) (L : Form d) :
    L y ≤ c * ∑ j ∈ s, |L (A j)| := by
  obtain ⟨x,hx,rfl⟩ := hy
  rw [form_output,mul_sum]
  exact sum_le_sum fun j _ => (le_abs_self _).trans (by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (mem_cube.mp hx j) (abs_nonneg _))

theorem reject_iff (hc : 0 ≤ c) :
    y ∉ body A s c ↔ ∃ L : Form d, c * ∑ j ∈ s, |L (A j)| < L y := by
  constructor
  · intro h
    obtain ⟨L,v,hv,he⟩ := separate h
    refine ⟨L,?_⟩
    rw [← optimum_value]
    rw [form_output]
    exact (hv _ (optimum_mem L A hc)).trans he
  · rintro ⟨L,hL⟩ hy
    exact (not_le_of_gt hL) (support_le hy L)

end
end Arithmetic.Body
