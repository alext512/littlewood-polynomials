import Arithmetic.BinaryLift

/-! Equation (26) with a binary quotient, division by two in the
specified class and A = 0 for the trivial quotient. -/
namespace Arithmetic
open Finset Polynomial
noncomputable section

variable {l k n : ℕ} {P V G H W A : ℤ[X]} {s : Finset ℕ} {r : Bool}

structure Initial (n k : ℕ) (r : Bool) (P V G W A : ℤ[X]) : Prop where
  grade : W.natDegree ≤ n-1-P.natDegree
  binary : BinaryCoeffs W
  quotient : P.map modTwo * W.map modTwo = ones (ZMod 2) n
  fixed : reflect (n-1-P.natDegree) W = W
  fits : A.natDegree ≤ n-1-P.natDegree
  half : V ∣ (G-W) - 2*A
  requested : r = true → reflect (n-1-P.natDegree) A = A
  trivial : V = 1 → A = 0
  lift : Lift n k r P V G (P*(W+2*A))

theorem Lift.initial (hp : P.Monic) (hr : P.reverse = C ((-1:ℤ)^k) * P)
    (hl : P.natDegree ≤ n-1) (h : Lift n k r P V G H) :
    ∃ W A, Initial n k r P V G W A := by
  obtain ⟨Q,rfl⟩ := h.dvd
  have hq : Q.natDegree ≤ n-1-P.natDegree := by
    by_cases hz : Q = 0
    · simp [hz]
    have hb := h.1
    rw [natDegree_mul hp.ne_zero hz] at hb
    omega
  obtain ⟨W,hw,he,hbin⟩ := binary_rep_exact (Q.map modTwo) (natDegree_map_le.trans hq)
  have he' : (P*W).map modTwo = ones (ZMod 2) n := by
    rw [Polynomial.map_mul,he,← Polynomial.map_mul,h.2.1]
  have hw' := binary_palindrome hp hr hl hw hbin he'
  have hu := he'
  rw [Polynomial.map_mul] at hu
  by_cases hv : V = 1
  · subst V
    refine ⟨W,0,hw,hbin,hu,hw',by simp,one_dvd _,by simp,fun _ => rfl,?_⟩
    rw [mul_zero,add_zero]
    refine ⟨natDegree_mul_le.trans (by omega),he',?_,fun _ => ?_⟩
    · rw [mul_one,← mul_sub]
      exact dvd_mul_right _ _
    · rw [turn_mul hr hl hw,hw']
  obtain ⟨A,hb,rfl⟩ := parity_half hq hw he.symm
  refine ⟨W,A,hw,hbin,hu,hw',hb,?_,?_,fun e => (hv e).elim,h⟩
  · have hd := h.2.2.1
    rw [← mul_sub,mul_dvd_mul_iff_left hp.ne_zero] at hd
    rw [sub_sub,← neg_sub]
    exact dvd_neg.mpr hd
  · intro hm
    have hh := h.2.2.2 hm
    rw [turn_mul hr hl hq] at hh
    exact half_fixed (mul_left_cancel₀ hp.ne_zero hh) hw'

theorem twenty_six (hn : 0 < n) (hp : P.Monic) (hr : P.reverse = C ((-1:ℤ)^k) * P)
    (hs : ∀ i ∈ s, IsPrimePow i) (hl : P.natDegree + (listPoly s).natDegree ≤ n-1)
    (ha : Admissible n r P (listPoly s) G) :
    ∃ W A, Initial n k r P (listPoly s) G W A :=
  (ha.lift hn hp hr hs hl).elim fun _ h => h.initial hp hr (by omega)

end
end Arithmetic
