import Sw.LeanComplex

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Refinement
open Sieve
set_option exponentiation.threshold 6000000

variable {v : Tag} {p i j d k n r a b c m t β W M D R : ℕ} {s : Frame}
variable {F A S Z : ℤ[X]} {w : Symmetry.Seq ℝ}

open Symmetry Reflection
variable {u U : Seq ℝ} {E : Finset ℕ} {f : Word}

open Spectrum
variable {z : ℂ} {g : Seq ℂ}

def Band (s : Frame) (k : ℕ) (z : ℂ) (d : ℕ) : Prop :=
  (z = 1 ∧ d = k) ∨ ∃ v ∈ s.tests, IsPrimitiveRoot z (idx v) ∧ d = s.count v

def psi (n : ℕ) (z : ℂ) (P : ℂ[X]) : Seq ℂ :=
  fun i => z^i * P.eval ((i:ℂ)/n)

def Tests (s : Frame) (k n : ℕ) (w : Seq ℝ) (A : ℤ[X]) : Prop :=
  ∀ z d, Band s k z d → ∀ P : ℂ[X], P.natDegree < d →
    ∑ i ∈ range n, ((w i:ℂ)-A.coeff i)*psi n z P i = 0

theorem in_space (h : Band s k z d) (hi : i < d) :
    wave z i ∈ sources s k s.count := by
  rcases h with ⟨rfl,rfl⟩|⟨v,hv,pr,rfl⟩
  · exact Or.inl ⟨i,hi,by funext j; simp [wave]⟩
  exact Or.inr ⟨v,hv,z,pr,i,hi,rfl⟩

theorem psi_expansion {P : ℂ[X]} (hd : P.natDegree < d) (n : ℕ) (z : ℂ) :
    psi n z P = ∑ i ∈ range d, (P.coeff i/(n:ℂ)^i) • wave z i := by
  funext j
  rw [psi,eval_eq_sum_range' hd,mul_sum,Finset.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [Pi.smul_apply,smul_eq_mul,wave,div_pow]
  simp only [div_eq_mul_inv]
  ring

theorem test_zero (h : Aligned s k n w A) : Tests s k n w A := by
  intro z d f P hp
  change form n w A (psi n z P) = _
  rw [psi_expansion hp,map_sum]
  refine sum_eq_zero fun i hi => ?_
  have e : wave z i ∈ listSpace s k s.count := Submodule.subset_span (in_space f (mem_range.mp hi))
  rw [map_smul,complex_zero h (span_iff.mp e),smul_zero]

end Refinement

end
end Shortest.Frequency
