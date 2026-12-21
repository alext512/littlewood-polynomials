import Sw.TrimOdd
import Sw.LeanEquivalent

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

theorem trim_zero (al : AlignedWith (basket s k) k n w A) (h : act (kept s k) g = 0) :
    form n w A g = 0 := by
  obtain ⟨p,q⟩ := real_imag h
  change (∑ i ∈ range n, ((w i:ℂ)-A.coeff i)*g i) = 0
  apply Complex.ext
  · simpa only [Complex.re_sum,Complex.mul_re,Complex.sub_re,Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im,Complex.intCast_re,Complex.intCast_im,
      sub_zero,zero_mul,Complex.zero_re] using al _ p
  simpa only [Complex.im_sum,Complex.mul_im,Complex.sub_re,Complex.sub_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.intCast_re,Complex.intCast_im,
    sub_zero,zero_mul,add_zero,Complex.zero_im] using al _ q

def ThinBand (s : Frame) (k : ℕ) (z : ℂ) (d : ℕ) : Prop :=
  (z = 1 ∧ d = k) ∨ ∃ v ∈ s.tests, IsPrimitiveRoot z (idx v) ∧ d = (limit s k) v

def ThinTests (s : Frame) (k n : ℕ) (w : Seq ℝ) (A : ℤ[X]) : Prop :=
  ∀ z d, ThinBand s k z d → ∀ P : ℂ[X], P.natDegree < d →
    ∑ i ∈ range n, ((w i:ℂ)-A.coeff i)*psi n z P i = 0

theorem trim_space (h : ThinBand s k z d) (hi : i < d) :
    wave z i ∈ sources s k (limit s k) := by
  rcases h with ⟨rfl,rfl⟩|⟨v,hv,pr,rfl⟩
  · exact Or.inl ⟨i,hi,by funext j; simp [wave]⟩
  exact Or.inr ⟨v,hv,z,pr,i,hi,rfl⟩

theorem thin_zero (h : AlignedWith (basket s k) k n w A) : ThinTests s k n w A := by
  intro z d f P hp
  change form n w A (psi n z P) = _
  rw [psi_expansion hp,map_sum]
  refine sum_eq_zero fun i hi => ?_
  have e : wave z i ∈ listSpace s k (limit s k) := Submodule.subset_span (trim_space f (mem_range.mp hi))
  rw [map_smul,trim_zero h (span_iff.mp e),smul_zero]

theorem thin_power (h : ThinTests s k n w A) (hn : 0 < n)
    (b : ThinBand s k z d) (hi : i < d) : form n w A (wave z i) = 0 := by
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

theorem thin_iff (pn : 0 < n) :
    ThinTests s k n w A ↔ AlignedWith (basket s k) k n w A := by
  refine ⟨?_,thin_zero⟩
  intro t U h
  have space : listSpace s k (limit s k) ≤ LinearMap.ker (form n w A) := by
    apply Submodule.span_le.mpr
    intro g hg
    rw [SetLike.mem_coe,LinearMap.mem_ker]
    rcases hg with ⟨i,hi,rfl⟩|⟨v,hv,z,hz,i,hi,rfl⟩
    · have e := thin_power t pn (z:=1) (Or.inl ⟨rfl,rfl⟩) hi
      rw [show (fun j : ℕ => (j:ℂ)^i) = wave 1 i by funext j; simp [wave]]
      exact e
    exact thin_power t pn (Or.inr ⟨v,hv,hz,rfl⟩) hi
  have hh : lift U ∈ listSpace s k (limit s k) := by
    rw [span_iff]
    change act (piece (basket s k) k) (lift U) = _
    rw [lift_op,h]
    funext i; simp [lift]
  have z := LinearMap.mem_ker.mp (space hh)
  change (∑ i ∈ range n, ((w i:ℂ)-A.coeff i)*(U i:ℂ)) = 0 at z
  exact_mod_cast z

end Refinement

end
end Shortest.Frequency
