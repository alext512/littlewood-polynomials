import F167.Collision

/-! A simultaneous sum-of-squares choice of stride saves a full factor of D. -/
namespace F167
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section
open Symmetry

variable {D n q x : ℕ} {u : ℕ → ℝ} {g : ℕ → ℤ}
    {B L : ℤ[X]} {η : ℝ} {k : ℕ}

theorem stride_sum {back : Bool} (hr : room n x q D back)
    (hs : (D:ℝ)^2 * (∑ i ∈ range n, u i ^ 2) < q * η^2) :
    ∃ b, 0 < b ∧ b ≤ q ∧
      (D:ℝ)*(∑ j ∈ range D, u (sampleAt back x b (j+1)) ^ 2) < η^2 := by
  let f := fun i j => u (sampleAt back x (i+1) (j+1)) ^ 2
  have he : ∑ i ∈ range q, ∑ j ∈ range D, f i j ≤
      D * (∑ i ∈ range n, u i ^ 2) := by
    rw [sum_comm]
    simpa only [sum_const,card_range,nsmul_eq_mul] using
      sum_le_sum (s := range D) (fun j hj => stride_sq (u := u) hr (mem_range.mp hj))
  have hh : ∑ i ∈ range q, (D:ℝ) * (∑ j ∈ range D, f i j) < q * η^2 := by
    rw [← mul_sum]
    rw [sq,mul_assoc] at hs
    exact (mul_le_mul_of_nonneg_left he (by positivity)).trans_lt hs
  by_contra! h
  apply not_le.mpr hh
  simpa only [sum_const,card_range,nsmul_eq_mul] using
    sum_le_sum (s := range q) (fun i hi => h (i+1) (Nat.succ_pos _) (mem_range.mp hi))

/-- The factor D from Cauchy applies once to the whole tail. -/
theorem short_tail (ha : Tiny B L D) (hc : ∀ i, |L.coeff i| ≤ 1)
    (he : 0 < η) (hη : η ≤ 1/2) (h0 : |u 0| ≤ 1/2)
    (hi : ∃ z : ℤ, act L u 0 = (z:ℝ))
    (hs : (D:ℝ)*(∑ j ∈ range D, u (j+1) ^ 2) < η^2) : |u 0| ≤ η := by
  let a := fun j => (L.coeff (j+1) : ℝ)
  let t := ∑ j ∈ range D, a j * u (j+1)
  have hc' : (∑ j ∈ range D, (a j)^2) ≤ (D:ℝ) := by
    have hh (j : ℕ) (_hj : j ∈ range D) : (a j)^2 ≤ (1:ℝ) := by
      have hh' : |a j| ≤ 1 := by unfold a; exact_mod_cast hc (j+1)
      rw [← sq_abs]
      simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) hh' 2
    simpa using sum_le_sum hh
  have ht : |t| < η := by
    apply lt_of_pow_lt_pow_left₀ 2 he.le
    rw [sq_abs]
    exact (sum_mul_sq_le_sq_mul_sq (range D) a (fun j => u (j+1))).trans_lt
      ((mul_le_mul_of_nonneg_right hc' (by positivity)).trans_lt hs)
  have hu : act L u 0 = t + (L.coeff 0:ℝ)*u 0 := by
    rw [act_range _ _ _ (Nat.lt_succ_of_le ha.degree),sum_range_succ']
    simp only [Nat.zero_add]
    rfl
  have hv : |act L u 0| < 1 := by
    rw [hu]
    apply (abs_add_le _ _).trans_lt
    rw [abs_mul,ha.cst,one_mul]
    linarith
  have hz := int_vanish hi hv
  rw [hu] at hz
  have heq : |t| = |u 0| := by
    rw [eq_neg_of_add_eq_zero_left hz,abs_neg,abs_mul,ha.cst,one_mul]
  exact heq.symm.le.trans ht.le

theorem uniform (ha : Tiny B L D) (hc : ∀ i, |L.coeff i| ≤ 1)
    (hr : Recurs n (B.map toReal) (u - liftZ g)) (hm : B.Monic)
    (hv : B.reverse = C ((-1:ℤ)^k) * B)
    (hn : ∀ i < n, |u i| ≤ 1/2) (hroom : 2*(D*q) ≤ n)
    (he : 0 < η) (hη : η ≤ 1/2)
    (hs : (D:ℝ)^2 * (∑ i ∈ range n, u i ^ 2) < q * η^2) :
    ∀ x < n, |u x| ≤ η := by
  intro i hi
  obtain ⟨back,hb⟩ := stride_room hroom hi
  obtain ⟨b,_,hbi,hd⟩ := stride_sum hb hs
  have hx : sampleAt back i b 0 = i := by simp [sampleAt]
  have hi' := ha.integral hr hm hv hb hbi
  have ha' := short_tail ha hc he hη (u := u ∘ sampleAt back i b)
    (by simpa only [Function.comp_apply,hx] using hn i hi) hi' hd
  simpa only [Function.comp_apply,hx] using ha'

end
end F167
