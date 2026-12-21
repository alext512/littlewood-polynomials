import Arithmetic.SmallStencil
import Arithmetic.Sample

/-! The Cauchy estimate in (17) with an explicit constant.
The integer in the sampled recurrence can be nonzero. -/
namespace Arithmetic.Grid
open Finset Polynomial
open Symmetry (act sampleAt liftZ)
noncomputable section

variable {n k D q x : ℕ} {u : ℕ → ℝ} {g : ℕ → ℤ} {P A : ℤ[X]}

theorem nearest {x y : ℝ} (hx : |x| ≤ 1/2) (h : ∃ z : ℤ, y + x = z) :
    |x| ≤ |y| := by
  by_contra! hlt
  have he := Symmetry.int_vanish h ((abs_add_le y x).trans_lt (by linarith))
  rw [eq_neg_of_add_eq_zero_left he,abs_neg] at hlt
  exact lt_irrefl _ hlt

theorem single_stride (h : Tiny P A D) (hc : ∀ i, |A.coeff i| ≤ 1)
    (hu : |u 0| ≤ 1/2) (hint : ∃ z : ℤ, act A u 0 = (z:ℝ)) :
    u 0 ^ 2 ≤ D * ∑ j ∈ range D, u (j+1) ^ 2 := by
  let f (j : ℕ) := (A.coeff (j+1) : ℝ)
  let v (j : ℕ) := u (j+1)
  have he : |u 0| ≤ |∑ j ∈ range D, f j * v j| := by
    have e : |(A.coeff 0:ℝ) * u 0| = |u 0| := by rw [abs_mul,h.cst,one_mul]
    rw [← e]
    apply nearest (e.trans_le hu)
    simpa only [Symmetry.act_range _ _ _ (Nat.lt_succ_of_le h.degree),
      Finset.sum_range_succ',zero_add,f,v] using hint
  have hs : ∑ j ∈ range D, (f j)^2 ≤ (D:ℝ) := by
    have e (i : ℕ) : (f i)^2 ≤ 1 := by
      have hh : |f i| ≤ 1 := by dsimp [f]; exact_mod_cast hc (i+1)
      simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) hh 2
    simpa using sum_le_sum (s := range D) (fun j _ => e j)
  have hx := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs,sq_abs] at hx
  exact (hx.trans (sum_mul_sq_le_sq_mul_sq _ f v)).trans
    (mul_le_mul_of_nonneg_right hs (by positivity))

theorem all_strides (h : Tiny P A D) (hc : ∀ i, |A.coeff i| ≤ 1)
    (hu : Recurs n (P.map toReal) (u-liftZ g))
    (hp : P.Monic) (hr : P.reverse = C ((-1:ℤ)^k) * P)
    (near : ∀ i < n, |u i| ≤ 1/2) (size : 2*(D*q) ≤ n) (hx : x < n) :
    (q:ℝ) * (u x)^2 ≤ (D:ℝ)^2 * ∑ i ∈ range n, (u i)^2 := by
  obtain ⟨back,hrm⟩ := Symmetry.stride_room size hx
  let f (i j : ℕ) := u (sampleAt back x (i+1) (j+1)) ^ 2
  have he (i : ℕ) (hi : i ∈ range q) :
      u x ^ 2 ≤ D * ∑ j ∈ range D, f i j := by
    have hh := h.integral hu hp hr hrm (show i+1 ≤ q from mem_range.mp hi)
    have h0 : sampleAt back x (i+1) 0 = x := by simp [sampleAt]
    simpa only [Function.comp_apply,h0,f] using single_stride h hc
      (u := u ∘ sampleAt back x (i+1)) (by simpa only [Function.comp_apply,h0] using near x hx) hh
  have hs := sum_le_sum he
  rw [sum_const,card_range,nsmul_eq_mul,← mul_sum,sum_comm] at hs
  rw [sq (D:ℝ),mul_assoc]
  apply hs.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  simpa only [sum_const,card_range,nsmul_eq_mul,f] using
    sum_le_sum (s := range D) (fun j hj => Symmetry.stride_sq (u := u) hrm (mem_range.mp hj))

theorem square_estimate (h : Tiny P A D) (hc : ∀ i, |A.coeff i| ≤ 1)
    (hu : Recurs n (P.map toReal) (u-liftZ g))
    (hp : P.Monic) (hr : P.reverse = C ((-1:ℤ)^k) * P)
    (near : ∀ i < n, |u i| ≤ 1/2) (hD : 0 < D) (hx : x < n) :
    (u x)^2 ≤ (4 * (D:ℝ)^3 / n) * ∑ i ∈ range n, (u i)^2 := by
  let E := ∑ i ∈ range n, (u i)^2
  have hE : 0 ≤ E := by unfold E; positivity
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [div_mul_eq_mul_div,le_div_iff₀' hn]
  by_cases ht : n < 4*D
  · have hb : (n:ℝ) ≤ 4 * (D:ℝ)^3 := by
      exact le_trans (by exact_mod_cast ht.le : (n:ℝ) ≤ 4 * D)
        (mul_le_mul_of_nonneg_left (le_self_pow₀ (by exact_mod_cast hD) (by decide)) (by norm_num))
    exact mul_le_mul hb (single_le_sum (fun j _ => sq_nonneg (u j)) (mem_range.mpr hx))
      (sq_nonneg _) (by positivity)
  let q := (n-1) / (2*D)
  have hlo : 2 * (D*q) ≤ n := by
    rw [← Nat.mul_assoc,Nat.mul_comm (2*D)]
    exact (Nat.div_mul_le_self (n-1) (2*D)).trans (Nat.sub_le _ _)
  have hh : n-1 < q * (2*D) + 2*D := Nat.lt_div_mul_add (by positivity)
  rw [Nat.mul_comm q, Nat.mul_assoc] at hh
  have hhi : n ≤ 4*D*q := by rw [Nat.mul_assoc]; omega
  calc
    _ ≤ (4*(D:ℝ)*q) * (u x)^2 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hhi) (sq_nonneg _)
    _ = (4*(D:ℝ)) * (q * (u x)^2) := mul_assoc _ _ _
    _ ≤ (4*(D:ℝ)) * (D^2 * E) := mul_le_mul_of_nonneg_left
      (all_strides h hc hu hp hr near hlo hx) (by positivity)
    _ = _ := by unfold E; ring

end
end Arithmetic.Grid
