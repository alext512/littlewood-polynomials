import Sw.Orthogonal

namespace Shortest.Edge
open Polynomial Finset Rays Reflection
open scoped ComplexConjugate
noncomputable section

variable {p i j n : ℕ} {z : ℂ} {u : Word}

theorem matrix (hz : IsPrimitiveRoot z p) (b : ℕ → ℤ) :
    ∑ a ∈ range p, ((∑ i ∈ range p, (b i:ℂ)*(z^a)^i) *
        conj (∑ i ∈ range p, (b i:ℂ)*(z^a)^i)) =
      (p:ℂ) * ∑ i ∈ range p, (b i:ℂ)^2 := by
  simp only [map_sum,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [sum_comm]
  calc
    _ = ∑ j ∈ range p, if j=i then (p:ℂ)*b j*b i else 0 :=
      sum_congr rfl fun j hj => component hz (mem_range.mp hj) (mem_range.mp hi) (b j) (b i)
    _ = _ := by rw [sum_ite_eq',if_pos hi]; ring

theorem square_sum (hp : 0 < p) (hz : IsPrimitiveRoot z p) (F : ℤ[X]) :
    ∑ a ∈ range p, ‖aeval (z^a) F‖^2 = (p:ℝ) * ∑ i ∈ range p, (slot p i F:ℝ)^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.sq_norm,←Complex.mul_conj,Complex.ofReal_mul,
    Complex.ofReal_natCast,Complex.ofReal_pow,Complex.ofReal_intCast]
  rw [←matrix hz (fun i => slot p i F)]
  apply sum_congr rfl
  intro i _
  rw [folded hp (by rw [←pow_mul,Nat.mul_comm,pow_mul,hz.pow_eq_one,one_pow] : (z^i)^p=1)]

theorem parseval (hp : Nat.Prime p) (hz : IsPrimitiveRoot z p) (s : Signs n u) :
    ∑ a ∈ range p, ‖aeval (z^a) (poly n u)‖^2 ≤ ((n:ℝ)+p)^2 := by
  rw [square_sum hp.pos hz]
  have term (i : ℕ) (hi : i ∈ range p) :
      (slot p i (poly n u):ℝ)^2 ≤ (((n/p+1:ℕ):ℝ))^2 := by
    have e : weight u 0 = u := by funext j; simp [weight]
    have h := row_capacity s hp.pos (mem_range.mp hi)
    rw [size_split n hp.pos (mem_range.mp hi),←row_slot,e] at h
    obtain ⟨hl,hu,_⟩ := h
    have c : (if i < n%p then 1 else 0) ≤ 1 := by split <;> decide
    have h1 : |slot p i (poly n u)| ≤ ((n/p+1:ℕ):ℤ) := by rw [abs_le]; omega
    rw [←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (by
      rw [←Int.cast_abs]
      simpa only [Int.cast_natCast] using (Int.cast_le (R:=ℝ)).mpr h1) _
  calc
    _ ≤ (p:ℝ) * ∑ _i ∈ range p, (((n/p+1:ℕ):ℝ))^2 :=
      mul_le_mul_of_nonneg_left (sum_le_sum term) (by positivity)
    _ = ((p:ℝ)*((n/p+1:ℕ):ℝ))^2 := by rw [sum_const,card_range,nsmul_eq_mul]; ring
    _ ≤ _ := by
      apply pow_le_pow_left₀ (by positivity)
      exact_mod_cast (show p*(n/p+1) ≤ n+p by rw [mul_add,mul_one]; exact Nat.add_le_add_right (Nat.mul_div_le _ _) _)

end
end Shortest.Edge
