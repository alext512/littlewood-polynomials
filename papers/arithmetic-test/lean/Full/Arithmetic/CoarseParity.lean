import Arithmetic.CoarseLists
import Arithmetic.BinaryOrder

/-! Binary factorization and the contrast between the two examples. -/
namespace Arithmetic.Examples
open Polynomial Finset
noncomputable section

theorem three_binary (i : ℕ) :
    ones F₂ (3*2^i) = (X-1)^(2^i-1) * cyclotomic 3 F₂ ^ (2^i) := by
  apply mul_right_cancel₀ first_irred.ne_zero
  have he : (X^3-1:F₂[X]) = cyclotomic 3 F₂ * (X-1) := by
    rw [cyclotomic_prime,geom_sum_mul]
  have h : 0 < 2^i := by positivity
  rw [ones,geom_sum_mul,← binary_diff,he,mul_pow,mul_right_comm _ _ (X-1),
    ← pow_succ,Nat.sub_add_cancel h,mul_comm]

theorem binary_fortyEight :
    (orderPoly 5 7 * listPoly (retained 5 7 (7/8))).map modTwo ∣ ones F₂ 48 := by
  rw [PV_fortyEight,Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_pow,
    Polynomial.map_pow,Polynomial.map_add,Polynomial.map_sub,map_cyclotomic,map_X,
    Polynomial.map_one,← CharTwo.sub_eq_add,← pow_add]
  rw [show 48 = 3*2^4 by decide,three_binary]
  exact mul_dvd_mul (pow_dvd_pow _ (by decide)) (dvd_pow_self _ (by decide))

theorem zero_parity {n : ℕ} {P V : ℤ[X]} (h : (P*V).map modTwo ∣ ones F₂ n) :
    Parity n P V 0 := by
  rw [Polynomial.map_mul] at h
  obtain ⟨Q,hQ⟩ := h
  exact ⟨_,hQ.trans (mul_assoc _ _ _),by simp⟩

theorem zero_class (r : Bool) :
    Success 5 48 7 r (7/8) 0 0 := by
  refine ⟨by decide,cap_fortyEight,⟨zero_parity binary_fortyEight,fun _ => ?_⟩,
    fun _ => 0,fun _ _ => by simp,?_⟩
  · simp [ClassMirror]
  · simp [Realizes,wordPoly]

theorem coarse_pass (r : Bool) : Box 5 48 7 r (7/8) 0 := ⟨0,zero_class r⟩

theorem binary_twelve : ones F₂ 12 = ((X-1:ℤ[X])^3).map modTwo * cyclotomic 3 F₂ ^ 4 := by
  rw [show 12 = 3*2^2 by decide,three_binary,Polynomial.map_pow,Polynomial.map_sub,map_X,
    Polynomial.map_one]
  rfl

theorem odd_two (z : ℤ) : modTwo z = 1 ↔ Odd z := by
  have h : ∀ x : F₂, x = 1 ↔ x ≠ 0 := by decide
  rw [h,← Int.not_even_iff_odd,even_iff_two_dvd]
  change ((z : F₂) ≠ 0) ↔ _
  rw [ne_eq,ZMod.intCast_zmod_eq_zero_iff_dvd]
  norm_num

theorem parity_twelve (G : ℤ[X]) :
    Parity 12 ((X-1)^3) (X+1) G ↔ Odd (G.eval (-1)) := by
  have hQ : (X+1:ℤ[X]).map modTwo ∣ G.map modTwo - cyclotomic 3 F₂ ^ 4 ↔
      Odd (G.eval (-1)) := by
    rw [← odd_two,← eval₂_at_apply,← eval_map,Polynomial.map_add,map_X,Polynomial.map_one,
      map_neg,map_one,CharTwo.neg_eq,← CharTwo.sub_eq_add]
    have h : (X-1:F₂[X]) = X-C (1:F₂) := by rw [C_1]
    rw [h,dvd_iff_isRoot,IsRoot.def,eval_sub,eval_pow,cyclotomic_three,eval_add,eval_add,
      eval_pow,eval_X,eval_one,sub_eq_zero,show ((1:F₂)^2+1+1)^4 = 1 by decide]
  constructor
  · rintro ⟨Q,he,hd⟩
    have h : Q = cyclotomic 3 F₂ ^ 4 := by
      apply mul_left_cancel₀ (a := ((X-1:ℤ[X])^3).map modTwo)
      · rw [Polynomial.map_pow,Polynomial.map_sub,map_X,Polynomial.map_one]
        exact pow_ne_zero 3 first_irred.ne_zero
      · exact he.symm.trans binary_twelve
    rw [h] at hd
    exact hQ.mp hd
  · exact fun h => ⟨_,binary_twelve,hQ.mpr h⟩

end
end Arithmetic.Examples
