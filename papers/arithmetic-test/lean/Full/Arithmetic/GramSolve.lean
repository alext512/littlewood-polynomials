import Arithmetic.FullGram

/-! Solve the equations against the conjugate columns and retain a
pointwise coefficient budget. -/
namespace Arithmetic.Legendre
open Polynomial Finset Filter
open scoped ComplexConjugate Classical
noncomputable section

variable {m n k b o : ℕ} {S : ℝ}

def measure (b o : ℕ) (u : ℕ → ℂ) (i : Index m k) :=
  (∑ t ∈ range b, u t * mode b o i t) / b

def synthesize (b o : ℕ) (x : Index m k → ℂ) (t : ℕ) :=
  ∑ j, conj (mode b o j t) * x j

theorem measure_sub (b o : ℕ) (u v : ℕ → ℂ) :
    measure (m := m) (k := k) b o (u-v) = measure b o u - measure b o v := by
  ext i : 1
  simp only [measure,Pi.sub_apply,sub_mul,sum_sub_distrib,sub_div]

theorem measure_synthesis (b o : ℕ) (x : Index m k → ℂ) :
    measure b o (synthesize b o x) = (gram m k b o).mulVec x := by
  funext i
  rw [measure,Matrix.mulVec,dotProduct]
  simp only [gram,entry,synthesize,sum_mul,div_mul_eq_mul_div,sum_div]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by unfold mode; ring

theorem mode_bound (hm : Regular m) (hk : k ≤ cap m) (ho : o ≤ 1)
    (i : Index m k) {t : ℕ} (ht : t < b) :
    ‖mode b o i t‖ ≤ bound (m^5) := by
  rw [mode,column,norm_mul,norm_pow,primitive_norm (index_pos i) (primitive i),one_pow,
    one_mul,Complex.norm_real,Real.norm_eq_abs]
  exact column_sup (index_level hm hk i) (point_mem (by omega) (by omega))

theorem synthesize_bound (hm : Regular m) (hk : k ≤ cap m) (ho : o ≤ 1)
    (x : Index m k → ℂ) {t : ℕ} (ht : t < b) :
    ‖synthesize b o x t‖ ≤ Fintype.card (Index m k) * (bound (m^5) * ‖x‖) := by
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (bound (m^5) * ‖x‖) ?_).trans_eq ?_)
  · intro j _
    rw [norm_mul,Complex.norm_conj]
    exact mul_le_mul (mode_bound hm hk ho j ht) (norm_le_pi_norm x j) (norm_nonneg _)
      (by unfold bound; positivity)
  · rw [card_univ,nsmul_eq_mul]

theorem solve (hm : Regular m) (hm' : 32768 ≤ m) (hk0 : 0 < k) (hk : k ≤ cap m)
    (hb : m^36 ≤ b) (ho : o ≤ 1) (hS : 0 ≤ S)
    (y : Index m k → ℂ) (hy : ∀ i, ‖y i‖ ≤ S) :
    ∃ u : ℕ → ℂ, measure b o u = y ∧
      ∀ t < b, ‖u t‖ ≤ 336 * (m:ℝ)^10 * S := by
  have h := gram_small hm hm' hk0 hk hb ho
  let x := ((gram m k b o)⁻¹).mulVec y
  refine ⟨synthesize b o x,by rw [measure_synthesis]; exact h.solve y,?_⟩
  intro t ht
  have hx : ‖x‖ ≤ 2*S :=
    (h.inverse_bound y).trans (mul_le_mul_of_nonneg_left
      ((pi_norm_le_iff_of_nonneg hS).mpr hy) (by norm_num))
  have hm5 : (1:ℝ) ≤ (m:ℝ)^5 := by exact_mod_cast one_le_pow₀ (n := 5) (show 1 ≤ m by omega)
  have he : bound (m^5) ≤ 4*(m:ℝ)^5 := by rw [bound,Nat.cast_pow]; linarith
  refine (synthesize_bound hm hk ho x ht).trans ?_
  calc _
      ≤ (42*(m:ℝ)^5) * (4*(m:ℝ)^5 * (2*S)) :=
        mul_le_mul (index_card hm hk0 hk)
          (mul_le_mul he hx (norm_nonneg _) (by positivity))
          (by unfold bound; positivity) (by positivity)
    _ = _ := by ring

end
end Arithmetic.Legendre
