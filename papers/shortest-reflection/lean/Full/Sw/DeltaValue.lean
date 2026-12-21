import Sw.PoleRemoved
import Sw.FiberMoment
import Sw.ChainUnits
import Sw.Lift

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Adjustments
open Symmetry Spectrum Factors
open scoped ComplexConjugate
set_option exponentiation.threshold 6000000

variable {v : Tag} {p i j d k n r a b c m t W M R : ℕ} {s : Frame}
variable {F A G S Z P Q T : ℤ[X]} {u y : ℤ} {z : ℂ}

def value (A : ℤ[X]) (k : ℕ) (z : ℂ) := Spectrum.raw (Poles.cast A) k z

theorem signal_val (A : ℤ[X]) (k : ℕ) (z : ℂ) :
    value A k z = act A (wave z k) 0 := by
  rw [value,raw_signal,Poles.cast,Spectrum.agrees]

theorem val_sub (A B : ℤ[X]) (k : ℕ) (z : ℂ) :
    value (A-B) k z = value A k z-value B k z := by
  simp only [signal_val,act_sub,Pi.sub_apply]

theorem val_sum (A B : ℤ[X]) (k : ℕ) (z : ℂ) :
    value (A+B) k z = value A k z+value B k z := by
  simp only [signal_val,act_add,Pi.add_apply]

theorem val_scale (m : ℤ) (A : ℤ[X]) (k : ℕ) (z : ℂ) :
    value (C m*A) k z = m*value A k z := by
  rw [signal_val,act_mul,act_C,signal_val]

theorem val_power (e : aeval z P = 0) (b : ℕ) (Q : ℤ[X]) :
    (∀ i < b, value (P^b*Q) i z = 0) ∧
    value (P^b*Q) b z = b.factorial*(z*aeval z (derivative P))^b * aeval z Q := by
  have g : derivative (Poles.cast P) = Poles.cast (derivative P) :=
    derivative_map _ _
  have f := paper_9 (show (Poles.cast P).eval z = 0 by rw [Poles.at_cast,e]) b (Poles.cast Q)
  rw [g,Poles.at_cast,Poles.at_cast] at f
  simpa only [value,Poles.cast,Polynomial.map_mul,Polynomial.map_pow] using f

theorem val_same (pd : 0 < d) (prim : IsPrimitiveRoot z d)
    {B : ℤ[X]} (h : phi d^(b+1) ∣ A-B) : value A b z = value B b z := by
  rw [←sub_eq_zero,←val_sub]
  obtain ⟨Q,hQ⟩ := h
  rw [hQ]
  exact (val_power ((point pd prim).mp (dvd_refl _)) (b+1) Q).1 _ (Nat.lt_succ_self _)

end Adjustments

end
end Shortest.Frequency
