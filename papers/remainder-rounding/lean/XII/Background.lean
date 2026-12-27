import XII.MaskMean

/-! All off-frequency errors from the fixed background and the remaining input coordinates. -/
namespace XII.Frame
open Finset Filter Polynomial Arithmetic
open Arithmetic.Legendre
open scoped Classical Topology ComplexConjugate
noncomputable section

variable {P Q n k l r d t e Z D i j : ℕ} {S : Finset Node} {m : ℕ → ℕ}
  {z w : ℂ} {τ ε V : ℝ} {G : ℤ[X]}

theorem pulse_error (hp : IsPrimePow P) (hs : Spectral t (pulse P Z))
    (hn : 0 < n) (hz : IsPrimitiveRoot z d) (hd : d ∈ Icc 1 D) (ht : t ≤ D)
    (hi : i ≤ D) (he : d ≠ t) :
    ‖colSum n i (pulse P Z) z‖ ≤ error n D := by
  obtain ⟨hd0,hd1⟩ := mem_Icc.mp hd
  have ha := Nat.mul_pos hs.positive hd0
  have hu : Function.Periodic (fun x => pulse P Z x * z^x) (t*d) :=
    (cyclic hs.periodic (dvd_mul_right _ _)).mul (cyclic (cycles_pow hz.pow_eq_one) (dvd_mul_left _ _))
  have hb (x : ℕ) : ‖pulse P Z x*z^x‖ ≤ 1 := by
    rw [norm_mul,norm_pow,primitive_norm hd0 hz,one_pow,mul_one]
    exact pulse_bound hp _ _
  have hx : ∑ x ∈ range (t*d), pulse P Z x*z^x = (↑(t*d:ℕ):ℂ)*0 := by
    rw [mul_zero]
    exact hs.absent (dvd_mul_right _ _) (dvd_mul_left _ _) hz he
  have hh := quadrature hn ha hu hb (by norm_num : ‖(0:ℂ)‖ ≤ 1) hx hi (Nat.zero_le D)
  simp only [ite_self,sub_zero] at hh
  rw [single_eq,cross_eq,map_one,mul_one]
  have hD := hd0.trans hd1
  exact hh.trans (error_mono ((Nat.mul_le_mul ht hd1).trans
    (by rw [← sq]; exact Nat.pow_le_pow_right hD (by decide)))
    (by exact_mod_cast hD) n)

theorem background_error (h : Tuned P Q r n k l t Z τ)
    (hd : d ∈ Icc 1 (4*k)) (hz : IsPrimitiveRoot z d) (hi : i ≤ 4*k) (he : d ≠ t) :
    ‖colSum n i (scaled P Z n k t τ) z‖ ≤ error n (4*k) := by
  have hx : colSum n i (scaled P Z n k t τ) z =
      (intensity n k t τ:ℂ)*colSum n i (pulse P Z) z := by
    simp only [colSum,scaled,mul_assoc,mul_sum,← mul_div_assoc]
  rw [hx,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h.quant.range.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) h.quant.range.2).trans
    (pulse_error h.left h.support h.npos hz hd (mem_Icc.mp h.idx).2 hi he)

theorem boxes (h : Tuned P Q r n k l t Z τ) (i : ℕ) :
    (weightJ P i = 0 ∧ ‖scaled P Z n k t τ i‖ ≤ 1-2*τ) ∨
    (scaled P Z n k t τ i = 0 ∧ ‖weightJ P i‖ ≤ (↑(4*k:ℕ):ℝ)) := by
  by_cases hh : selected P i
  · right
    refine ⟨?_,(weight_bound h.left _).trans (by exact_mod_cast (mem_Icc.mp h.p_index).2)⟩
    rw [scaled,pulse,pattern_zero h.left hh,Int.cast_zero,mul_zero]
  left
  refine ⟨if_neg hh,?_⟩
  rw [scaled,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h.quant.range.1]
  exact (mul_le_of_le_one_right h.quant.range.1 (pulse_bound h.left _ _)).trans h.quant.upper

def desired (n t : ℕ) (S : Finset Node) (H : ℤ[X]) (u : Box S) : ℂ :=
  if IsPrimitiveRoot u.val.1 t then 0 else values n S H u

theorem desired_active {H : ℤ[X]} (f : Face Q n k r m G H) (p : Prices Q n k r l ε)
    (h : Tuned P Q r n k l t Z τ) (g : FullData P Q n k l t Z τ G)
    (u : Box (rows (4*k) m)) (hu : desired n t _ H u ≠ 0) :
    (∃ d, belongs m (4*k) u.val d ∧ Active P Q r l d u.val.2) ∧
      ‖desired n t _ H u‖ ≤ decay n (1/2-ε) := by
  obtain ⟨d,hd,hz,hj⟩ := rows_mem.mp u.property
  have hx : ¬IsPrimitiveRoot u.val.1 t := fun ht => hu (if_pos ht)
  rw [desired,if_neg hx] at hu ⊢
  obtain ⟨ha,hb⟩ := f.activity p h g hd (fun he => hx (he ▸ hz)) hz hj hu
  exact ⟨⟨d,⟨hd,hz,hj⟩,ha⟩,hb⟩

end
end XII.Frame
