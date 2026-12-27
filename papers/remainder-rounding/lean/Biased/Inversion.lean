import Biased.Product
import Biased.Orthogonal

namespace Biased
open Finset

/-! The characteristic product is the average with respect to the
sign mass, and averaging over all frequencies selects integer zero. -/

noncomputable section
open Real
variable {m k L : ℕ}

def factor (w x : ℝ) : ℂ :=
  ∑ b : Bool, (tilt w b : ℂ) * cis (sign b * x)
def transform (A : Table m k) (w : Bias m) (a : Mode k L) :=
  ∏ j, factor (w j) (π * phaseRow A a j)

theorem exchange (A : Table m k) (s : Sample m) (a : Mode k L) :
    ∏ j, cis (sign (s j) * (π * phaseRow A a j)) = character (output A s) a := by
  unfold character char1
  rw [← cis_sum,← cis_sum]
  congr 1
  simp only [phaseRow,step,output,Int.cast_sum,Int.cast_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  apply sum_congr rfl
  intro j _
  ring

theorem expectation (A : Table m k) (w : Bias m) (a : Mode k L) :
    transform A w a = ∑ s : Sample m, (weight w s : ℂ) * character (output A s) a := by
  unfold transform factor
  rw [← independent w (fun j b => cis (sign b * (π * phaseRow A a j)))]
  exact sum_congr rfl fun s _ => by rw [exchange]

theorem inversion (hl : 0 < L) {A : Table m k} (h : budget A L) (w : Bias m) :
    ∑ a : Mode k L, transform A w a = (probability A w : ℂ) * L^k := by
  simp only [expectation]
  rw [sum_comm,probability,Complex.ofReal_sum,sum_mul]
  apply sum_congr rfl
  intro s _
  rw [← mul_sum,exact_zero hl h s]
  split <;> simp

theorem inversion_real (hl : 0 < L) {A : Table m k} (h : budget A L) (w : Bias m) :
    ∑ a : Mode k L, (transform A w a).re = probability A w * L^k := by
  have t := congrArg Complex.re (inversion hl h w)
  rw [Complex.re_sum] at t
  exact t.trans (by norm_cast)

theorem factor_re (w x : ℝ) : (factor w x).re = cos x := by
  rw [factor,Fintype.sum_bool]
  simp [sign,tilt]
  ring

theorem factor_im (w x : ℝ) : (factor w x).im = w * sin x := by
  rw [factor,Fintype.sum_bool]
  simp [sign,tilt]
  ring

theorem at_zero (w : ℝ) : factor w 0 = 1 := by
  apply Complex.ext <;> simp [factor_re,factor_im]

def origin (k : ℕ) (hl : 0 < L) : Mode k L := fun _ => ⟨0,hl⟩

theorem origin_term (A : Table m k) (w : Bias m) (hl : 0 < L) :
    transform A w (origin k hl) = 1 := by
  simp [transform,origin,phaseRow,at_zero]

end

end Biased
