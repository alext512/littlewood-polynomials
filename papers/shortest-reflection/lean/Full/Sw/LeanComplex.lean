import Sw.LeanProjectOdd
import Sw.Spectrum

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

theorem real_imag (h : act F g = 0) :
    act F (fun j => (g j).re) = 0 ∧ act F (fun j => (g j).im) = 0 := by
  constructor
  · funext i
    have e := congrArg Complex.re (congrFun h i)
    simp only [act, Polynomial.sum,Complex.re_sum,Complex.mul_re,Complex.intCast_re,
      Complex.intCast_im,zero_mul,sub_zero,Pi.zero_apply,Complex.zero_re] at e
    exact e
  funext i
  have e := congrArg Complex.im (congrFun h i)
  simp only [act, Polynomial.sum,Complex.im_sum,Complex.mul_im,Complex.intCast_re,
    Complex.intCast_im,zero_mul,add_zero,Pi.zero_apply,Complex.zero_im] at e
  exact e

def form (n : ℕ) (w : Seq ℝ) (A : ℤ[X]) : Seq ℂ →ₗ[ℂ] ℂ where
  toFun g := ∑ i ∈ range n, ((w i:ℂ)-A.coeff i)*g i
  map_add' x y := by simp only [Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' c x := by
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm ..

theorem complex_zero (al : Aligned s k n w A) (h : act (s.complete k) g = 0) :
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

end Refinement

end
end Shortest.Frequency
