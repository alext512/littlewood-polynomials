import XII.FrameGram

/-! Repair a masked synthesis by the full unweighted Gram matrix on the exact root list. -/
namespace XII.Frame
open Finset Filter Polynomial Arithmetic
open Arithmetic.Legendre
open scoped Classical Topology ComplexConjugate
noncomputable section

variable {S : Finset Node} {D n t : ℕ} {a f : ℕ → ℂ} {τ T : ℝ} {Y x : Box S → ℂ}

def residualCost (n D : ℕ) := (1+(D:ℝ)^3)*error n D

def repairCost (n D : ℕ) := (D:ℝ)^3 * (bound D * (2*residualCost n D))

structure Room (n D : ℕ) (T τ : ℝ) : Prop where
  positive : 0 < n
  small : (D:ℝ)^3*error n D ≤ 1/2
  input : T ≤ 1
  room : (D:ℝ)*((D:ℝ)^3*(bound D*T)) ≤ 1-2*τ
  correction : repairCost n D ≤ τ

structure Plan (n D : ℕ) (S : Finset Node) (Y x : Box S → ℂ)
    (a f : ℕ → ℂ) (T τ : ℝ) : Prop where
  bounded : Bounded S D
  size : ‖x‖ ≤ T
  boxes : ∀ i < n, (a i = 0 ∧ ‖f i‖ ≤ 1-2*τ) ∨ (f i = 0 ∧ ‖a i‖ ≤ D)
  baseline : ∀ i, ‖Y i - (read n f i + x i)‖ ≤ error n D
  masked : ∀ i j, x j ≠ 0 → ‖(weighted n S a - 1) i j‖ ≤ error n D

theorem Plan.start (h : Plan n D S Y x a f T τ) (hs : Room n D T τ) (ht : t < n) :
    ‖(f+a*synthesis n x) t‖ ≤ 1-2*τ := by
  rw [Pi.add_apply,Pi.mul_apply]
  rcases h.boxes t ht with ⟨he,hu⟩|⟨he,hu⟩
  · rwa [he,zero_mul,add_zero]
  rw [he,zero_add,norm_mul]
  have hb : 0 ≤ bound D := by unfold bound; positivity
  exact (mul_le_mul hu (h.bounded.synth_bound x ht) (norm_nonneg _) (by positivity)).trans
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h.size hb) (by positivity)) (by positivity)).trans hs.room)

theorem Plan.mismatch (h : Plan n D S Y x a f T τ) (hs : Room n D T τ) (i : Box S) :
    ‖((weighted n S a).mulVec x - x) i‖ ≤ (D:ℝ)^3 * error n D := by
  have he : (weighted n S a).mulVec x - x = (weighted n S a - 1).mulVec x := by
    rw [Matrix.sub_mulVec,Matrix.one_mulVec]
  rw [he,Matrix.mulVec,dotProduct]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (error n D) ?_).trans ?_)
  · intro j _
    by_cases hj : x j = 0
    · rw [hj,mul_zero,norm_zero]; exact error_nonneg _ _
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) ((norm_le_pi_norm x j).trans
      (h.size.trans hs.input))).trans (h.masked i j hj)
  rw [card_univ,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right h.bounded.card_le (error_nonneg _ _)

theorem Plan.residual (h : Plan n D S Y x a f T τ) (hs : Room n D T τ) :
    ‖Y - read n (f+a*synthesis n x)‖ ≤ residualCost n D := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (by positivity) (error_nonneg _ _))).mpr
  intro i
  rw [read_add,synth_weighted,Pi.sub_apply,Pi.add_apply]
  have he : Y i - (read n f i + (weighted n S a).mulVec x i) =
      (Y i - (read n f i + x i)) - ((weighted n S a).mulVec x - x) i := by
    rw [Pi.sub_apply]
    ring
  rw [he,add_mul,one_mul]
  exact (norm_sub_le _ _).trans (add_le_add (h.baseline i) (h.mismatch hs i))

theorem Plan.solve (h : Plan n D S Y x a f T τ) (hs : Room n D T τ) :
    ∃ w : ℕ → ℂ, read n w = Y ∧ ∀ t < n, ‖w t‖ ≤ 1-τ := by
  have hg : SmallError (gram n S) (error n D) := ⟨error_nonneg _ _,
    h.bounded.gram_error hs.positive,(mul_le_mul_of_nonneg_right h.bounded.card_le
      (error_nonneg _ _)).trans hs.small⟩
  let w := f+a*synthesis n x
  let y := ((gram n S)⁻¹).mulVec (Y-read n w)
  refine ⟨w+synthesis n y,?_,?_⟩
  · rw [read_add,read_synth,hg.solve]
    abel
  intro t ht
  have hy : ‖y‖ ≤ 2*residualCost n D :=
    (hg.inverse_bound _).trans (mul_le_mul_of_nonneg_left (h.residual hs) (by norm_num))
  have hb : 0 ≤ bound D := by unfold bound; positivity
  have he : ‖synthesis n y t‖ ≤ τ :=
    (h.bounded.synth_bound y ht).trans ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hy hb) (by positivity)).trans hs.correction)
  rw [Pi.add_apply]
  exact (norm_add_le _ _).trans ((add_le_add (h.start hs ht) he).trans_eq (by ring))

end
end XII.Frame
