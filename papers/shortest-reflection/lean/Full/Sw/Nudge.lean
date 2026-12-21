import Sw.MatrixBias
import Sw.Mirrored

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Symmetry Smooth

variable {m n k i r : ℕ} {s : Frame} {E : Finset ℕ}
    {g : E → ℕ → ℝ} {a : E → ℝ} {w : Seq ℝ} {M : ℝ} {A S : ℤ[X]} {f : Word}

theorem Aligned.perturb (h : Aligned s k n w A)
    (q : ∀ i : E, Neutral s k n i (g i)) (a : E → ℝ) :
    Aligned s k n (fun j => w j + ∑ i : E, a i*g i j) A := by
  intro U hu
  simp_rw [add_sub_right_comm,add_mul,sum_mul]
  rw [sum_add_distrib,h U hu,zero_add,sum_comm]
  apply sum_eq_zero
  intro i _
  simp_rw [mul_assoc]
  rw [←mul_sum,(q i).neutral U hu,mul_zero]

structure Requests (n : ℕ) (E : Finset ℕ) (f : Word) : Prop where
  within : E ⊆ range n
  signs : ∀ i ∈ E, f i = 1 ∨ f i = -1
  few : 2^300 * E.card ≤ n

theorem real_sign (p : ∀ i ∈ E, f i = 1 ∨ f i = -1) (h : i ∈ E) :
    |(f i:ℝ)| = 1 := by
  rcases p i h with a|a <;> norm_num [a]

theorem Ready.move (h : Ready s r n S A w)
    (size : 2^115 ≤ n) (t : r+1+4*s.U^2 ≤ 2^55)
    (le : E ⊆ range n) (few : 2^299*E.card ≤ n)
    (p : ∀ i ∈ E, f i = 1 ∨ f i = -1) :
    ∃ z, Aligned s (r+1) n z A ∧ Available n z E ∧
      (∀ i ∈ E, z i = f i) ∧ (∀ i < n, |z i| = 1 ↔ i ∈ E) := by
  have v (i : E) := neutral size t (mem_range.mp (le i.property))
  choose g q using v
  let b : E → ℝ := fun i => f i - w i
  have pn : 0 < n := by omega
  have l (i : E) : |b i| ≤ 2 := by
    refine le_trans (abs_sub _ _) ?_
    rw [real_sign p i.property]
    linarith [h.flat i]
  obtain ⟨a,y,hb⟩ := solve pn few q b l
  let z : Seq ℝ := fun j => w j + ∑ i : E, a i*g i j
  have init (i : ℕ) (hi : i ∈ E) : z i = f i := by
    have d := congrFun y ⟨i,hi⟩
    change (∑ j : E, a j*g j i) = (f i:ℝ)-w i at d
    unfold z
    rw [d]
    ring
  have at_eq (i : ℕ) (hi : i ∈ E) : |z i| = 1 := by rw [init i hi,real_sign p hi]
  have away (i : ℕ) (hi : i ∉ E) : |z i| ≤ 9998/10000 := by
    have d := Smooth.outside (i:=i) pn few q univ
      (fun j _ ex => hi (ex.symm ▸ j.property)) (by norm_num : (0:ℝ) ≤ 4) hb
    exact (abs_add_le (w i) (∑ j : E, a j*g j i)).trans (by linarith [h.flat i])
  refine ⟨z,h.equal.perturb q a,⟨?_,fun i _ => away i,le,?_⟩,init,?_⟩
  · intro j _
    by_cases hj : j ∈ E
    · exact (at_eq j hj).le
    exact (away j hj).trans (by norm_num)
  · omega
  intro i _
  refine ⟨fun u => ?_,at_eq i⟩
  by_cases hx : i ∈ E
  · exact hx
  have t0 := away i hx
  rw [u] at t0
  norm_num at t0

end
end Shortest.Frequency
