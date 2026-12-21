import Symmetry.Split

namespace Symmetry
open Finset

open Polynomial
noncomputable section

/-! Combine the two different tests on the same integral correction.
No projection on a high-degree polynomial space is used. -/

variable {a b k s L Z n : ℕ} {u : Seq ℝ} {g : Seq ℤ}
    {E : ℤ[X]} {M : ℝ}

theorem int_op_real (g : Seq ℤ) (A : ℤ[X])
    (h : act A (liftZ g) = 0) : act A g = 0 := by
  unfold liftZ at h
  rw [act_cast] at h
  funext i
  have t := congrFun h i
  simpa only [Pi.zero_apply,Int.cast_eq_zero] using t

theorem int_repeat_real (g : Seq ℤ) (h : Repeats b (liftZ g)) : Repeats b g :=
  repeats_iff.mpr (int_op_real _ _ (repeats_iff.mp h))

theorem collapse (p : 0 < L) (cop : Nat.Coprime 29 L) (ord : k = 28*s+4)
    (low : delta L ^ k ∣ E) (high : E ∣ delta Z ^ k) (base : L ∣ Z)
    (per : act (delta (29*L) ^ k) u = 0) (f : Plain k (u - liftZ g))
    (v : act (delta (29*L)) (act E u) = 0)
    (h : act (delta (29*L)^7) (act (delta 29 ^ k) u) = 0)
    (small : ∀ i < 29*L, |act E u i| ≤ M) (gap : 2*M < 29^(s-7)) :
    ∃ a c : Seq ℝ, u = a + c ∧ act (delta Z ^ k) a = 0 ∧ Repeats 29 c := by
  have ve := f.integral ((pow_dvd_pow_of_dvd (delta_one L) k).trans low)
  have he := f.integral (pow_dvd_pow_of_dvd (delta_one 29) k)
  rw [ve] at v small
  rw [he] at h
  have perV := int_repeat_real _ (repeats_iff.mpr v)
  have d := E_multiple (s := s) (int_op_real _ _ h) (E := E) (by rwa [← ord])
  rw [act_swap] at d
  have pp := force_period perV cop p d small gap
  have pr : Repeats 29 (act E u) := by
    rw [ve]
    intro i
    unfold liftZ
    rw [pp]
  have target : act (delta (29*Z) ^ k) u = 0 :=
    act_kill (pow_dvd_pow_of_dvd (delta_dvd (mul_dvd_mul dvd_rfl base)) k) per
  apply split_mode (by omega) target
  obtain ⟨Q,hQ⟩ := high
  rw [hQ,mul_comm,act_mul]
  exact pr.op _

end

end Symmetry
