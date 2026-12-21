import Sw.Centered

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

variable {d m p i j b t a k n r u e : ℕ} {F G : ℤ[X]} {y : Word}

theorem geo_divides (_hd : 0 < d) (he : 0 < e) (h : ¬ e ∣ d) :
    phi e ∣ layer e d := by
  have hz := Complex.isPrimitiveRoot_exp e he.ne'
  rw [point he hz]
  have z := congrArg (aeval (Complex.exp (2 * Real.pi * Complex.I / e))) (layer_identity e d)
  rw [map_mul,map_sub,map_one,map_pow,aeval_X,map_sub,map_one,map_pow,aeval_X,
      (hz.pow_eq_one_iff_dvd _).mpr (dvd_mul_right _ _),sub_self] at z
  exact (mul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr (mt (hz.pow_eq_one_iff_dvd _).mp h))

theorem Wraps.preserved (h : Wraps d y) (e b : ℕ) (F : ℤ[X]) :
    tint y (layer e d ^ b * F) = layer e d ^ b * tint y F := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [pow_succ',mul_assoc,h.geometric,ih,←mul_assoc]

theorem Wraps.killed (h : Wraps d y) (hd : 0 < d) (he : 0 < e)
    (n : ¬ e ∣ d) (dv : layer e d^b ∣ F) :
    phi e^b ∣ tint y F := by
  obtain ⟨G,rfl⟩ := dv
  rw [h.preserved]
  exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (geo_divides hd he n) _) _

theorem subcycle (hp : Nat.Prime p) (e : d=p^(a+1)) (h : i ∣ d) (ne : i ≠ d) :
    i ∣ p^a := by
  rw [e] at h ne
  obtain ⟨k,le,rfl⟩ := (Nat.dvd_prime_pow hp).mp h
  have lt : k < a+1 := lt_of_le_of_ne le (fun f => ne (by rw [f]))
  exact pow_dvd_pow _ (Nat.le_of_lt_succ lt)

theorem ZeroSum.killed (z : ZeroSum p m y) (dvd : e ∣ m) (dv : layer p m ^ b ∣ F) :
    phi e^b ∣ tint y F := by
  have g : phi e ∣ X^m-1 := by
    obtain ⟨i,rfl⟩ := dvd
    rw [pow_mul]
    exact (cyclotomic.dvd_X_pow_sub_one e ℤ).trans
      (by simpa using sub_dvd_pow_sub_pow (X^e:ℤ[X]) 1 i)
  exact (pow_dvd_pow_of_dvd g _).trans (z.divides dv)

end
end Shortest.Frequency
