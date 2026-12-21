import Arithmetic.FourierTarget

/-! A local test for reaching a prescribed column sum.
No bound on the height of the odd lift is needed. -/
namespace Arithmetic.Fourier
open Finset Biased
noncomputable section

variable {m k L : ℕ} {A : Table m k} {H : Fin m → ℤ} {w u : Bias m}
variable {δ B : ℝ}

theorem variance_lower (hδ : 0 ≤ δ) {x : ℝ} (h : |x| ≤ 1 - δ) :
    δ ≤ variance x := by
  have hx : |x| ≤ 1 := by linarith
  have e : x^2 ≤ |x| := by
    simpa only [← sq,sq_abs] using mul_le_of_le_one_left (abs_nonneg x) hx
  unfold variance
  linarith

theorem cube_small (hw : bounded w) (hb : 1 ≤ B)
    (hu : ∀ j, |u j| ≤ 1 / (512 * B)) (he : energy w u ≤ B) :
    cubic w u ≤ 1/512 := by
  have hp : 0 < B := by linarith
  calc
    _ ≤ ∑ j, variance (w j) * (u j)^2 * (1 / (512 * B)) := by
      apply sum_le_sum
      intro j _
      rw [show (3:ℕ) = 2+1 by decide,pow_succ,sq_abs]
      calc
        _ ≤ variance (w j) * 1 * ((u j)^2 * (1/(512*B))) := by
          have := var_nonneg (hw j)
          gcongr
          · exact hw j
          · exact hu j
        _ = _ := by ring
    _ = energy w u * (1 / (512 * B)) := by rw [← sum_mul,energy]
    _ ≤ B * (1/(512*B)) := by gcongr
    _ = _ := by field_simp; ring

theorem row_square (hb : 1 ≤ B) {x y : ℝ} (hy : |y| ≤ 1 / (512 * B)) :
    variance x * y^2 ≤ 1/32 := by
  have e : |y| ≤ 1/8 := hy.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  exact (mul_le_of_le_one_left (sq_nonneg y) (sub_le_self 1 (sq_nonneg x))).trans
    (by nlinarith [abs_le.mp e])

theorem square_sum (hδ : 0 < δ) (hw : ∀ j, |w j| ≤ 1 - δ)
    (he : energy w u ≤ B) : ∑ j, (u j)^2 ≤ B / δ := by
  rw [le_div_iff₀' hδ,mul_sum]
  exact (sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
    (variance_lower hδ.le (hw j)) (sq_nonneg (u j))).trans he

/-- All quantifiers over modes are explicit. The assumptions on a close mode
are a bound for its centered residuals and equality at those residuals. -/
theorem hit_probability (hL : 2 ≤ L) (hk : 0 < k)
    (hl : ∀ t, |target A H t| + ∑ j, |A j t| < (L:ℤ))
    (hδ : 0 < δ) (hw : ∀ j, |w j| ≤ 1 - δ)
    (hodd : ∀ i, Odd (H i)) (hb : 1 ≤ B) (hsize : k * Real.log L ≤ B)
    (hclose : ∀ a : Mode k L, ∑ j, row A a j ^ 2 ≤ B / δ →
      (∀ j, |row A a j| ≤ 1 / (512 * B)) ∧
        ∑ j, w j * row A a j = ∑ j, (H j:ℝ) * row A a j) :
    1/2 * ((L:ℝ)^k)⁻¹ ≤ ∑ f ∈ hits A H, weight w f := by
  rw [← prob_fixed]
  have hw' : bounded w := fun j => (hw j).trans (sub_le_self _ hδ.le)
  suffices hh : Test (augment A H) (fixed w) (rnd (augment A H)) by
    obtain ⟨p,q⟩ := finite_fourier hL hk hh
    exact q.trans p
  refine ⟨lengths hl,bounded_fixed hw',row_bound _,?_⟩
  intro a he
  change energy (fixed w) (row (augment A H) a) ≤ _ at he
  rw [energy_fixed] at he
  have he' := he.trans hsize
  obtain ⟨hs,hmatch⟩ := hclose a (square_sum hδ hw he')
  refine ⟨?_,?_,matched_phase hodd a hmatch⟩
  · intro j
    change variance (fixed w j) * (row (augment A H) a j)^2 ≤ _
    refine Fin.cases ?_ (fun i => ?_) j
    · norm_num [variance,fixed]
    · rw [row_succ]
      exact row_square hb (hs i)
  · change cubic (fixed w) (row (augment A H) a) ≤ _
    rw [cubic_fixed]
    exact cube_small hw' hb hs he'

theorem target_budget (hm : ∀ t, (target A H t : ℝ) = ∑ j, w j * (A j t:ℝ))
    (hw : bounded w) (hl : ∀ t, 2 * ∑ j, |A j t| < (L:ℤ)) :
    ∀ t, |target A H t| + ∑ j, |A j t| < (L:ℤ) := by
  intro t
  have hb : |target A H t| ≤ ∑ j, |A j t| := by
    have e : |(target A H t : ℝ)| ≤ ∑ j, |(A j t:ℝ)| := by
      rw [hm t]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hw j)
    exact_mod_cast e
  linarith [hl t]

end
end Arithmetic.Fourier
