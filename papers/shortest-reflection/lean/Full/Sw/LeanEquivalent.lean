import Sw.LeanTests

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

theorem power_test (h : Tests s k n w A) (hn : 0 < n)
    (b : Band s k z d) (hi : i < d) : form n w A (wave z i) = 0 := by
  let P : ℂ[X] := C ((n:ℂ)^i) * X^i
  have l : P.natDegree < d :=
    natDegree_mul_le.trans_lt (by rwa [natDegree_C,natDegree_X_pow,zero_add])
  have e : psi n z P = wave z i := by
    funext j
    rw [psi,wave]
    unfold P
    rw [eval_mul,eval_C,eval_pow,eval_X,div_pow,
      mul_div_cancel₀ _ (pow_ne_zero i (by exact_mod_cast hn.ne' : (n:ℂ) ≠ 0)),mul_comm]
  rw [←e]
  exact h z d b P l

theorem tests_iff (pn : 0 < n) :
    Tests s k n w A ↔ Aligned s k n w A := by
  refine ⟨?_,test_zero⟩
  intro t U h
  have space : listSpace s k s.count ≤ LinearMap.ker (form n w A) := by
    apply Submodule.span_le.mpr
    intro g hg
    rw [SetLike.mem_coe,LinearMap.mem_ker]
    rcases hg with ⟨i,hi,rfl⟩|⟨v,hv,z,hz,i,hi,rfl⟩
    · have e := power_test t pn (z:=1) (Or.inl ⟨rfl,rfl⟩) hi
      rw [show (fun j : ℕ => (j:ℂ)^i) = wave 1 i by funext j; simp [wave]]
      exact e
    exact power_test t pn (Or.inr ⟨v,hv,hz,rfl⟩) hi
  have hh : lift U ∈ listSpace s k s.count := by
    rw [span_iff]
    change act (s.complete k) (lift U) = _
    rw [lift_op,h]
    funext i; simp [lift]
  have z := LinearMap.mem_ker.mp (space hh)
  change (∑ i ∈ range n, ((w i:ℂ)-A.coeff i)*(U i:ℂ)) = 0 at z
  exact_mod_cast z

end Refinement

end
end Shortest.Frequency
