import Residues.Joint

open Finset
namespace Residues
noncomputable section

variable {K : Type*} [Field K]

/-- At each site, add all of the desired prime corrections. -/
def corrections (R : Finset ℕ) (g : ℕ → ℕ → K) (j : ℤ) :=
  ∑ p ∈ R, table p (g p) j

def Centered (R : Finset ℕ) (g : ℕ → ℕ → K) :=
  ∀ p ∈ R, mean p (g p) = 0

/-- Equation (53), on all integer sites before restriction to the grid. -/
def output (J : ℕ) (ms : List ℕ) (R : Finset ℕ) (g : ℕ → ℕ → K) (S : K)
    (v l : Seq K) : Seq K :=
  chain J ms v + modulate (chain J ms l) (fun i => corrections R g i / S)

theorem output_value (J : ℕ) (ms : List ℕ) (R : Finset ℕ) (g : ℕ → ℕ → K) (S : K)
    (v l : Seq K) (j : ℤ) :
    output J ms R g S v l j =
      chain J ms v j + (chain J ms l j / S) * ∑ p ∈ R, g p (res p j) := by
  rw [output,Finsupp.add_apply,modulate_value,corrections]
  simp only [table]
  ring

theorem score_output (J : ℕ) (ms : List ℕ) (R : Finset ℕ) (g : ℕ → ℕ → K) (S : K)
    (v l : Seq K) (f : ℤ → K) :
    score (output J ms R g S v l) f =
      score (chain J ms v) f +
      (∑ p ∈ R, score (chain J ms l) (fun i => f i * table p (g p) i)) / S := by
  rw [output,score_add,score_modulate]
  congr 1
  have eq : (fun i => corrections R g i / S * f i) =
      fun i => (∑ p ∈ R, f i * table p (g p) i) * S⁻¹ := by
    funext i
    rw [corrections,← mul_sum]
    ring
  rw [eq,score_scale,score_sum _ R (fun p i => f i * table p (g p) i),div_eq_mul_inv]

end
end Residues
