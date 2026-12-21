import Sw.ChainRaw

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Spectrum
open Symmetry

variable {L n k q d e p i j b t G D h : ℕ} {u : Seq ℂ}
  {m μ : ℕ → ℕ} {s : Finset ℕ} {z : ℂ} {P Q : ℂ[X]} {A B : ℤ[X]}

theorem first_jet (eq : P.eval z = 0) :
    ∃ R : ℂ[X], P = (X-C z)*R ∧ R.eval z = P.derivative.eval z := by
  obtain ⟨R,r⟩ := dvd_iff_isRoot.mpr eq
  refine ⟨R,r,?_⟩
  rw [r,derivative_mul]
  simp

theorem paper_9 (eq : P.eval z = 0) (b : ℕ) (Q : ℂ[X]) :
    (∀ i < b, raw (P^b*Q) i z = 0) ∧
    raw (P^b*Q) b z = b.factorial*(z*P.derivative.eval z)^b * Q.eval z := by
  obtain ⟨R,r,der⟩ := first_jet eq
  have act_eq (i : ℕ) :
      raw (P^b*Q) i z = aeval jump (R^b*Q) ((step z^b) (wave z i)) 0 := by
    rw [raw_signal,show P^b*Q = (R^b*Q)*(X-C z)^b by rw [r,mul_pow]; ring,
      map_mul,Module.End.mul_apply,map_pow,step]
  constructor
  · intro i hi
    rw [act_eq,killed z hi,map_zero,Pi.zero_apply]
  have e : (step z^b) (wave z b) = fun j => (b.factorial:ℂ)*z^b*z^j :=
    funext (leading z b)
  rw [act_eq,e,harmonic,eval_mul,eval_pow,der,mul_pow,pow_zero]
  ring

theorem at_one (b : ℕ) (Q : ℂ[X]) :
    (∀ i < b, raw ((X-1)^b*Q) i 1 = 0) ∧
    raw ((X-1)^b*Q) b 1 = b.factorial * Q.eval 1 := by
  have zero : derivative ((X:ℂ[X])-1) = 1 := by rw [derivative_sub,derivative_one,derivative_X,sub_zero]
  have h := paper_9 (z:=1) (P:=X-1) (by simp) b Q
  rw [zero,eval_one,one_mul,one_pow,mul_one] at h
  exact h

end Spectrum

end
end Shortest.Frequency
