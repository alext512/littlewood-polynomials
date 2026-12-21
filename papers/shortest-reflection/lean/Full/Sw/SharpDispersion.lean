import Sw.SharpBoth
import Sw.Dispersion

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Short
open Symmetry

variable {A : ℤ[X]} {u c : Seq ℝ} {g : Seq ℤ} {k q L b x n r : ℕ}

theorem point_energy (m : |u 0| ≤ 1/2) (h : Cut k q L A) (height : ∀ i, -1 ≤ A.coeff i ∧ A.coeff i ≤ 1)
    (z : ∃ v : ℤ, act A u 0 = (v:ℝ)) :
    u 0 ^ 2 ≤ L*∑ i ∈ range L, u (i+1)^2 := by
  have t := local_tail m h z
  have g := pow_le_pow_left₀ (abs_nonneg _) t 2
  rw [sq_abs,sq_abs] at g
  apply g.trans
  refine (sum_mul_sq_le_sq_mul_sq _ (fun i => (A.coeff (i+1):ℝ))
    (fun i => u (i+1))).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  calc
    _ ≤ ∑ _ ∈ range L, (1:ℝ) := by
      refine sum_le_sum fun i _ => ?_
      obtain ⟨l,r⟩ : -(1:ℝ) ≤ A.coeff (i+1) ∧ (A.coeff (i+1):ℝ) ≤ 1 := by
        exact_mod_cast height (i+1)
      nlinarith
    _ = _ := by simp [mul_comm]

theorem stride_energy (h : Cut k q L A) (height : ∀ i, -1 ≤ A.coeff i ∧ A.coeff i ≤ 1) (p : Repeats q c) (f : Plain k (u - liftZ g - c))
    (near : ∀ i < n, |u i| ≤ 1/2) (hx : x < n) (width : 2*(L*r) ≤ n) :
    r*(u x ^ 2) ≤ L^2*energy n u := by
  obtain ⟨back,hr⟩ := stride_room width hx
  let e (i j : ℕ) := u (sampleAt back x (i+1) (j+1)) ^ 2
  have b (i) (hi : i ∈ range r) : u x ^ 2 ≤ L*∑ j ∈ range L, e i j := by
    have d := sample_mixed p f h back x (i+1)
      (fun hb => (Nat.mul_le_mul h.width.le (mem_range.mp hi)).trans (hr.2.1 hb))
    have w : sampleAt back x (i+1) 0 = x := by simp [sampleAt]
    have a := point_energy (u:=u ∘ sampleAt back x (i+1)) (by simpa [w] using near x hx) h height d
    simpa only [e,Function.comp_apply,w] using a
  calc
    _ = ∑ _ ∈ range r, u x ^ 2 := by simp
    _ ≤ ∑ i ∈ range r, L*∑ j ∈ range L, e i j := sum_le_sum b
    _ = L*∑ j ∈ range L, ∑ i ∈ range r, e i j := by rw [← mul_sum,sum_comm]
    _ ≤ L*∑ _ ∈ range L, energy n u := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact sum_le_sum fun j hj => stride_sq (u:=u) hr (mem_range.mp hj)
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]; ring

theorem dispersion (h : Cut k q L A) (height : ∀ i, -1 ≤ A.coeff i ∧ A.coeff i ≤ 1) (p : Repeats q c) (f : Plain k (u - liftZ g - c))
    (near : ∀ i < n, |u i| ≤ 1/2) (hx : x < n) (width : 4*L ≤ n) :
    n*(u x ^ 2) ≤ 4*(L:ℝ)^3*energy n u := by
  have pl : 0 < L := Nat.zero_lt_of_lt h.width
  let r := n/(2*L)
  have size : 2*(L*r) ≤ n := by rw [← Nat.mul_assoc]; exact Nat.mul_div_le _ _
  have fit : n < (r+1)*(2*L) := (Nat.div_lt_iff_lt_mul (by omega : 0 < 2*L)).mp (Nat.lt_succ_self _)
  have v : n ≤ 4*L*r := by
    rw [Nat.add_mul,one_mul,Nat.mul_comm r] at fit
    rw [Nat.mul_assoc] at fit ⊢
    omega
  calc
    _ ≤ (4*L*r:ℝ)*u x^2 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast v) (sq_nonneg _)
    _ = 4*L*(r*u x^2) := by ring
    _ ≤ 4*L*(L^2*energy n u) :=
      mul_le_mul_of_nonneg_left (stride_energy h height p f near hx size) (by positivity)
    _ = _ := by ring

end Short

end
end Shortest.Frequency
