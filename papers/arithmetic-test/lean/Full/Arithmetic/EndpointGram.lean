import Arithmetic.EndpointSynthesis

/-! The unnormalized first-segment mass controls the Legendre expansion
via the very same inverse used in (32). -/
namespace Arithmetic.Legendre
open Finset Polynomial Filter
open scoped Classical ComplexConjugate
noncomputable section

variable {m k b N : ℕ} {s : Finset ℕ} {h : ℕ → ℝ} {x : Index m k → ℂ}

theorem edge_inner_product (hm : Regular m) (hk : k ≤ cap m)
    (hx : ∀ j < b, synthesize b 1 x j = (h j:ℂ)) (i : Index m k) :
    ‖measure b 1 (synthesize b 1 x) i‖ ≤ bound (m^5) * (Margin.leftMass b h/b) := by
  rw [measure,norm_div,Complex.norm_natCast,← mul_div_assoc]
  refine div_le_div_of_nonneg_right ((norm_sum_le _ _).trans ?_) (by positivity)
  rw [Margin.leftMass,mul_sum]
  apply sum_le_sum
  intro j hj
  rw [hx j (mem_range.mp hj),norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_comm]
  exact mul_le_mul_of_nonneg_right (mode_bound hm hk le_rfl _ (mem_range.mp hj)) (abs_nonneg _)

theorem edge_coefficients (hm : Regular m) (hm' : 32768 ≤ m) (hk₀ : 0 < k)
    (hk : k ≤ cap m) (hb : m^36 ≤ b)
    (hx : ∀ j < b, synthesize b 1 x j = (h j:ℂ)) :
    ‖x‖ ≤ 2*(bound (m^5) * (Margin.leftMass b h/b)) := by
  have hh := (gram_small hm hm' hk₀ hk hb le_rfl).lower x
  rw [← measure_synthesis] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg
    (by unfold bound Margin.leftMass; positivity)).mpr (edge_inner_product hm hk hx)) (by norm_num))

theorem isolate_bound (hm : Regular m) (hk : k ≤ cap m) (x : Index m k → ℂ) (z : ℂ) :
    ‖expansion x (isolate z) 0‖ ≤
      Fintype.card (Index m k) * (bound (m^5) * ‖dualVector x‖) := by
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (bound (m^5) * ‖dualVector x‖) ?_).trans_eq ?_)
  · intro j _
    have hi : ‖isolate z (root j)‖ ≤ 1 := by unfold isolate; split <;> simp
    have hj : ‖x j‖ ≤ ‖dualVector x‖ := by
      simpa only [dualVector,Complex.norm_conj] using norm_le_pi_norm (dualVector x) j
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul ((mul_le_of_le_one_left (abs_nonneg _) hi).trans
      (column_sup (index_level hm hk _) ⟨le_rfl,zero_le_one⟩)) hj (norm_nonneg _)
      (by unfold bound; positivity)
  · rw [card_univ,nsmul_eq_mul]

theorem isolate_left (hm : Regular m) (hm' : 32768 ≤ m) (hk₀ : 0 < k)
    (hk : k ≤ cap m) (hb : m^36 ≤ b)
    (hx : ∀ j < b, synthesize b 1 (dualVector x) j = (h j:ℂ)) (z : ℂ) :
    ‖expansion x (isolate z) 0‖ ≤ condition (m^14) * (Margin.leftMass b h/b) := by
  have hm₀ : 1 ≤ m := by omega
  have hm₁ : (1:ℝ) ≤ m := by exact_mod_cast hm₀
  have hh := one_le_pow₀ (n:=5) hm₁
  have hB : bound (m^5) ≤ 4*(m:ℝ)^5 := by rw [bound,Nat.cast_pow]; linarith
  have he := edge_coefficients hm hm' hk₀ hk hb hx
  have hl : 0 ≤ Margin.leftMass b h/b := by unfold Margin.leftMass; positivity
  have hp : 0 ≤ bound (m^5) := by unfold bound; positivity
  calc
    _ ≤ _ := isolate_bound hm hk x z
    _ ≤ (42*(m:ℝ)^5) * ((4*(m:ℝ)^5) * (2*(4*(m:ℝ)^5 * (Margin.leftMass b h/b)))) := by
      have h' := index_card hm hk₀ hk
      apply mul_le_mul h' _ (by positivity) (by positivity)
      apply mul_le_mul hB _ (norm_nonneg _) (by positivity)
      exact he.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hB hl) (by norm_num))
    _ = 1344*(m:ℝ)^15 * (Margin.leftMass b h/b) := by ring
    _ ≤ _ := by
      unfold condition
      rw [Nat.cast_pow,← pow_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (by norm_num) (pow_le_pow_right₀ hm₁ (by decide)) (by positivity)
          (by norm_num)) hl

theorem legendre_edge (hm : Regular m) (hm' : 32768 ≤ m)
    (hs : Roster m k s) (hb : m^36 ≤ b) (hbN : b ≤ N) :
    Margin.EdgeEstimate (family m k s) N b (↑(m^14:ℕ) * condition (m^14)) := by
  intro c h hu _
  have hb₀ := (pow_pos (show 0 < m by omega) _).trans_le hb
  obtain ⟨x,hx,h₀⟩ := recover_endpoint hs hb₀ hbN hu
  have hv (z : ↥(nodes s)) (_ : z ∈ univ) :
      ‖((family m k s).rows c z).eval 0‖ ≤ condition (m^14) * (Margin.leftMass b h/b) := by
    rw [← h₀ z]
    exact isolate_left hm hm' hs.pos hs.bound hb hx _
  unfold Margin.Endpoint Margin.constants
  apply (sum_le_card_nsmul _ _ _ hv).trans
  rw [card_univ,nsmul_eq_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    (family_spectrum hs.room hs.bound hs.sub).size)
    (by unfold condition Margin.leftMass; positivity)

end
end Arithmetic.Legendre
