import Arithmetic.DenseReal
import Arithmetic.DigitScan
import Arithmetic.DecisionTest

/-! Full enumeration of the bounded integer classes. The zero class, when
admissible and the radius nonnegative, has the explicit zero word. -/
namespace Arithmetic.Machine
open Finset Polynomial

variable {p v g : Vec} {P V G : ℤ[X]} {n : ℕ} {r : Bool} {c : ℚ}

def attempt (n : ℕ) (r : Bool) (p v g : Vec) (c : ℚ) : Bool :=
  if allZero g && decide (0 ≤ c) then admissible n r p v g else fixed n r p v g c

def classes (n : ℕ) (r : Bool) (p v : Vec) (c : ℚ) : Bool :=
  search (integerHeight n (index (times p v))) (index v)
    (fun u => attempt n r p v (digits u) c)

theorem attempt_iff (ep : Encodes p P) (ev : Encodes v V) (eg : Encodes g G)
    (hp : P.Monic) (hv : V.Monic) (n : ℕ) (r : Bool) (c : ℚ) :
    attempt n r p v g c = true ↔ Feasible n r P V G (c:ℝ) := by
  rw [attempt]
  split_ifs with h
  · rw [Bool.and_eq_true,eg.allZero_iff,decide_eq_true_iff] at h
    obtain ⟨rfl,hc⟩ := h
    rw [admissible_iff ep ev eg hp hv]
    refine ⟨fun ha => ⟨ha,fun _ => 0,fun j _ => ?_,?_⟩,fun h => h.1⟩
    · rw [abs_zero]
      exact_mod_cast hc
    · simp [Realizes,wordPoly]
  exact fixed_iff ep ev eg hp hv n r c

theorem classes_iff (ep : Encodes p P) (ev : Encodes v V)
    (hp : P.Monic) (hv : V.Monic) (n : ℕ) (r : Bool) (c : ℚ) :
    classes n r p v c = true ↔ searchClasses n r P V c = true := by
  rw [classes,(ep.times ev).index_eq,ev.index_eq,search_iff,searchClasses,decide_eq_true_iff]
  constructor
  · rintro ⟨u,hu⟩
    refine ⟨decode u,mem_image.mpr ⟨u,mem_univ _,rfl⟩,?_⟩
    exact (testClass_iff hp hv n r _ c).mpr ((attempt_iff ep ev (digits_spec u) hp hv n r c).mp hu)
  rintro ⟨G,hG,hg⟩
  obtain ⟨u,_,rfl⟩ := mem_image.mp hG
  exact ⟨u,(attempt_iff ep ev (digits_spec u) hp hv n r c).mpr
    ((testClass_iff hp hv n r _ c).mp hg)⟩

end Arithmetic.Machine
