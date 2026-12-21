import Arithmetic.EndpointWord

/-! No optimization assumptions are needed. The endpoint construction
and the exact dual value give both directions for every class. -/
namespace Arithmetic.Examples
open Polynomial Finset
noncomputable section

variable {n : ℕ} {c : ℝ} {w : ℕ → ℝ}

theorem best_pos (hn : 2 < n) : 0 < best n := by
  have he : (2:ℝ) < n := by exact_mod_cast hn
  rw [best,sub_pos,div_lt_iff₀ (denom hn.le)]
  nlinarith

theorem alt_scale (n : ℕ) (w : ℕ → ℝ) (v : ℝ) :
    alt n (fun j => v*w j) = v * alt n w := by
  simp only [alt,mul_assoc,mul_sum]

theorem low_scale (h : low n w) (v : ℝ) : low n (fun j => v*w j) := by
  obtain ⟨h0,h1,h2⟩ := h
  simp only [low,mul_assoc,← mul_sum,h0,h1,h2,mul_zero,and_self]

theorem optimal_alt (hn : 2 < n) (he : Even n) (T c : ℝ) :
    (∃ w, (∀ j < n, |w j| ≤ c) ∧ low n w ∧ alt n w = T) ↔ |T| ≤ c * best n := by
  constructor
  · rintro ⟨w,hw,h,rfl⟩
    exact dual_bound hn.le he h hw
  · intro h
    let v := T/best n
    have hv : |v| ≤ c := by
      rw [show v = _ from rfl,abs_div,abs_of_pos (best_pos hn)]
      exact (div_le_iff₀ (best_pos hn)).mpr h
    refine ⟨fun j => v*edgeWord n j,fun j _ => ?_,low_scale (edge_low hn.le he) v,?_⟩
    · rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (edge_bounded hn.le j)).trans hv
    · rw [alt_scale,edge_alt hn.le]
      exact div_mul_cancel₀ _ (best_pos hn).ne'

theorem amplitude (hn : 2 < n) (he : Even n) (r : Bool) (G : ℤ[X]) (c : ℝ) :
    Feasible n r ((X-1)^3) (X+1) G c ↔
      Admissible n r ((X-1)^3) (X+1) G ∧ 8*|((G.eval (-1):ℤ):ℝ)| ≤ c * best n := by
  simp only [Feasible,realizes_alt,low_iff,optimal_alt hn he,abs_mul,abs_neg,
    abs_of_nonneg (by norm_num : (0:ℝ) ≤ 8)]

theorem class_twelve (r : Bool) (G : ℤ[X]) (c : ℝ) :
    Success 3 12 3 r (7/8) c G ↔
      Odd (G.eval (-1)) ∧ 11/15*|((G.eval (-1):ℤ):ℝ)| ≤ c := by
  rw [Success,P_twelve,V_twelve,amplitude (by decide) (by decide),admissible_twelve]
  rw [and_iff_right (by decide : 0 < 3),and_iff_right cap_twelve]
  apply and_congr_right
  intro _
  norm_num [best]
  constructor <;> intro h <;> linarith

theorem sharp_twelve (r : Bool) (c : ℝ) :
    Success 3 12 3 r (7/8) c (-1) ↔ 11/15 ≤ c := by
  rw [class_twelve,Int.odd_iff]
  norm_num

theorem box_twelve (r : Bool) (c : ℝ) : Box 3 12 3 r (7/8) c ↔ 11/15 ≤ c := by
  constructor
  · rintro ⟨G,hG⟩
    obtain ⟨ho,he⟩ := (class_twelve _ _ _).mp hG
    have hn : G.eval (-1) ≠ 0 := by rw [Int.odd_iff] at ho; omega
    have h : (1:ℝ) ≤ |((G.eval (-1):ℤ):ℝ)| := by exact_mod_cast Int.one_le_abs hn
    linarith
  · exact fun h => ⟨-1,(sharp_twelve r c).mpr h⟩

theorem edge_attains (r : Bool) :
    (∀ j < 12, |11/15 * edgeWord 12 j| ≤ 11/15) ∧
    Realizes 12 (orderPoly 3 3) (listPoly (retained 3 3 (7/8))) (-1)
      (fun j => 11/15 * edgeWord 12 j) ∧ Success 3 12 3 r (7/8) (11/15) (-1) := by
  refine ⟨fun j _ => ?_,?_,(sharp_twelve r _).mpr le_rfl⟩
  · rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 11/15)]
    exact mul_le_of_le_one_right (by norm_num) (edge_bounded (by decide) j)
  · rw [P_twelve,V_twelve,realizes_alt,low_iff,alt_scale,edge_alt (by decide)]
    exact ⟨low_scale (edge_low (by decide) (by decide)) _,by norm_num [best]⟩

end
end Arithmetic.Examples
