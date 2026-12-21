import Arithmetic.CycloField

/-! Continuation to negative indices. On each arithmetic progression
of step D! the formal expression is an ordinary polynomial. This
transports every annihilating identity to the two-sided sequence. -/
namespace Arithmetic.Harmonic
open Finset Polynomial
open scoped Classical
noncomputable section

variable {D : ℕ} {f : ℕ → ℕ} {v : ℕ → ℂ} {c : Coeffs D f} {P : ℂ[X]}

def continuation (c : Coeffs D f) (x : ℤ) :=
  ∑ t : Root D, rate t ^ x * eval (x:ℂ) (component c t)

theorem Expanded.start (hc : Expanded v c) (j : ℕ) : continuation c j = v j := by
  rw [hc.values j]
  simp only [continuation,zpow_natCast,Int.cast_natCast]

def ray (c : Coeffs D f) (x : ℤ) : ℂ[X] :=
  ∑ t : Root D, C (rate t^x) * (component c t).comp
    (C (x:ℂ) + C (D.factorial:ℂ)*X)

theorem ray_eval (c : Coeffs D f) (x : ℤ) (j : ℕ) :
    eval (j:ℂ) (ray c x) = continuation c (x + (↑(D.factorial*j:ℕ):ℤ)) := by
  rw [ray,eval_finset_sum,continuation]
  apply sum_congr rfl
  intro t _
  rw [eval_mul,eval_C,eval_comp,eval_add,eval_C,eval_mul,eval_C,eval_X,
    zpow_add₀ (rate_ne t),zpow_natCast,pow_mul,period,one_pow,mul_one]
  push_cast
  rfl

theorem ray_zero (x : ℤ) (D : ℕ) (P : ℂ[X])
    (h : ∀ j : ℕ, 0 ≤ x + (↑(D.factorial*j:ℕ):ℤ) → eval (j:ℂ) P = 0) : P = 0 := by
  let g : ℕ → ℂ := fun i => ((x.natAbs + i:ℕ):ℂ)
  have hg : Function.Injective g := fun i j he => Nat.add_left_cancel (Nat.cast_injective he)
  apply Polynomial.eq_zero_of_infinite_isRoot
  apply (Set.infinite_range_of_injective hg).mono
  rintro _ ⟨i,rfl⟩
  apply h
  have hh : x.natAbs+i ≤ D.factorial*(x.natAbs+i) :=
    Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
  omega

def twoSided (P : ℂ[X]) (V : ℤ → ℂ) (x : ℤ) :=
  ∑ i ∈ range (P.natDegree+1), P.coeff i * V (x+i)

theorem Expanded.transport (hc : Expanded v c) (hp : drive P v = 0) (x : ℤ) :
    twoSided P (continuation c) x = 0 := by
  let Q : ℂ[X] := ∑ i ∈ range (P.natDegree+1), C (P.coeff i) * ray c (x+i)
  have h (j : ℕ) : eval (j:ℂ) Q =
      twoSided P (continuation c) (x + (↑(D.factorial*j:ℕ):ℤ)) := by
    simp only [Q,eval_finset_sum,eval_mul,eval_C,ray_eval,twoSided]
    exact sum_congr rfl fun _ _ => by rw [add_right_comm]
  have hQ : Q = 0 := by
    apply ray_zero x D
    intro j hj
    rw [h,← Int.toNat_of_nonneg hj]
    let i := (x + (↑(D.factorial*j:ℕ):ℤ)).toNat
    have e : drive P v i = 0 := congrFun hp i
    rw [drive_range _ _ _ (Nat.lt_succ_self _)] at e
    simpa only [twoSided,← Nat.cast_add,hc.start] using e
  simpa only [hQ,eval_zero,mul_zero,Nat.cast_zero,add_zero] using (h 0).symm

end
end Arithmetic.Harmonic
