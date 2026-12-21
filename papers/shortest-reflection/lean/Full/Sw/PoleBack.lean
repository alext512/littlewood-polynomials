import Sw.PoleAcross

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Poles
open Symmetry Spectrum

variable {L n k q d e p i j b t G D h : ℕ} {u v a : Seq ℂ}
  {m μ : ℕ → ℕ} {s : Finset ℕ} {z w : ℂ} {P Q : ℂ[X]} {A B F T : ℤ[X]} {H : ℝ}


theorem left_inverse (pos : ∀ i ∈ s, 0 < i) (μ : ℕ → ℕ) :
    ∃ B : ℤ[X], fieldP s μ ∣ 1 - X*B := by
  let T : ℤ[X] := ∏ d ∈ s, (1-X^d)^μ d
  have l : fieldP s μ ∣ T := by
    refine prod_dvd_prod_of_dvd _ _ fun d _ => pow_dvd_pow_of_dvd ?_ _
    rw [←neg_sub]
    exact dvd_neg.mpr (cyclotomic.dvd_X_pow_sub_one d ℤ)
  have e : X ∣ 1 - T := by
    rw [X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,eval_one,sub_eq_zero]
    change 1 = evalRingHom (0:ℤ) T
    unfold T
    rw [map_prod]
    exact (prod_eq_one fun d hd => by
      simp only [map_pow, map_sub, map_one, coe_evalRingHom,eval_X,
        zero_pow (pos d hd).ne', sub_zero, one_pow]).symm
  obtain ⟨B,h⟩ := e
  exact ⟨B,by rw [←h,sub_sub_cancel];exact l⟩

theorem across_back (pos : ∀ i ∈ s, 0 < i)
    (inv : fieldP s μ ∣ 1 - X*B) (c : Family) (x : ℤ) :
    across s μ c x = act B (across s μ c (x+1)) := by
  have e := act_kill inv (across_kills pos μ c x)
  rwa [act_sub, act_one, mul_comm, act_mul, across_next pos, sub_eq_zero] at e

theorem across_operator (pos : ∀ i ∈ s, 0 < i) (μ : ℕ → ℕ) (x : ℤ) :
    ∃ B : ℤ[X], ∀ c : Family, across s μ c x = act B (expansion s μ c) := by
  obtain ⟨T,ht⟩ := left_inverse pos μ
  induction x using Int.induction_on with
  | hz => exact ⟨1,fun c => by rw [act_one,across_all]⟩
  | hp x ih =>
    obtain ⟨B,hB⟩ := ih
    exact ⟨X*B,fun c => by rw [act_mul,←hB,across_next pos]⟩
  | hn x ih =>
    obtain ⟨B,hB⟩ := ih
    refine ⟨T*B,fun c => ?_⟩
    rw [across_back pos ht,sub_add_cancel,act_mul,←hB]

end Poles

end
end Shortest.Frequency
