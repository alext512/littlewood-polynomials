import Sw.LeanPrecision
import Sw.Prescribe

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Refinement
open Sieve
set_option exponentiation.threshold 6000000

variable {v : Tag} {p i j d k n r a b c m t β W M D R : ℕ} {s : Frame}
variable {F A S Z : ℤ[X]} {w : Symmetry.Seq ℝ}

open Symmetry Smooth
variable {f : Word} {E : Finset ℕ}
theorem moved (h : Ready s r n S A w)
    (flat : ∀ i, |w i| ≤ 998941/1000000) (size : 2^115 ≤ n) (t : r+1+4*s.U^2 ≤ 2^55)
    (le : E ⊆ range n) (few : 2^299*E.card ≤ n)
    (p : ∀ i ∈ E, f i = 1 ∨ f i = -1) :
    ∃ z, Aligned s (r+1) n z A ∧ (∀ i, i ∉ E → |z i| ≤ 999/1000) ∧
      (∀ i ∈ E, z i = f i) ∧ (∀ i < n, |z i| = 1 ↔ i ∈ E) := by
  have v (i : E) := neutral size t (mem_range.mp (le i.property))
  choose g q using v
  let b : E → ℝ := fun i => f i - w i
  have pn : 0 < n := by omega
  have l (i : E) : |b i| ≤ 2 := by
    refine le_trans (abs_sub _ _) ?_
    rw [real_sign p i.property]
    linarith [flat i]
  obtain ⟨a,y,hb⟩ := solve pn few q b l
  let z : Seq ℝ := fun j => w j + ∑ i : E, a i*g i j
  have init (i : ℕ) (hi : i ∈ E) : z i = f i := by
    have d := congrFun y ⟨i,hi⟩
    change (∑ j : E, a j*g j i) = (f i:ℝ)-w i at d
    unfold z
    rw [d]
    ring
  have at_eq (i : ℕ) (hi : i ∈ E) : |z i| = 1 := by rw [init i hi,real_sign p hi]
  have away (i : ℕ) (hi : i ∉ E) : |z i| ≤ 999/1000 := by
    have d := Smooth.outside (i:=i) pn few q univ
      (fun j _ ex => hi (ex.symm ▸ j.property)) (by norm_num : (0:ℝ) ≤ 4) hb
    exact (abs_add_le (w i) (∑ j : E, a j*g j i)).trans (by linarith [flat i])
  refine ⟨z,h.equal.perturb q a,away,init,?_⟩
  intro i _
  refine ⟨fun u => ?_,at_eq i⟩
  by_cases hx : i ∈ E
  · exact hx
  have t0 := away i hx
  rw [u] at t0
  norm_num at t0

end Refinement

end
end Shortest.Frequency
