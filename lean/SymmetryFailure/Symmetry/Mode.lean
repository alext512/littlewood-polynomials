import Symmetry.Margins
import Symmetry.Wide
import Symmetry.Collapse

namespace Symmetry
open Finset

open Polynomial
noncomputable section

/-! A low-energy residual agrees throughout the original interval
with a sum of a step-Z polynomial and a 29-periodic sequence. -/

variable {t s k L Z n r : ℕ} {u : Seq ℝ} {g : Seq ℤ} {P : ℤ[X]} {c M : ℝ}

theorem op_small (bud : Budget P c) (fit : window t k L + P.natDegree ≤ n)
    (small : ∀ i < n, |u i| ≤ tiny t) (cut : c*tiny t ≤ M) :
    ∀ i < window t k L, |act P u i| ≤ M := by
  intro i hi
  refine (bud.at_index (tiny_pos _).le ?_).trans cut
  intro j hj
  exact small _ (by omega)

theorem op_truncate (h : Setup t s k L Z n) (f : Plain k (u - liftZ g))
    (per : act (delta (29*L) ^ k) u = 0)
    (d : delta 1 ^ k ∣ P)
    (sm : ∀ i < window t k L, |act P u i| ≤ M) (pm : 0 ≤ M)
    (gap : (2:ℝ)^r * M < ((2^(651000*t):ℕ):ℝ)^r) :
    act (delta (29*L) ^ r) (act P u) = 0 := by
  have int : Integral (act P u) := ⟨_, f.integral d⟩
  have pp := Nat.mul_pos (by decide : 0 < 29) h.short
  have big : 2 ≤ 2^(651000*t) := by
    simpa using n_two_le (by have := h.positive; omega : 1 ≤ 651000*t)
  exact degree_cut (by rw [act_swap,per,act_nil]) pp big int
    (le_refl (window t k L)) pm sm gap

theorem mode_global (h : Setup t s k L Z n)
    (f : Plain k (u - liftZ g)) (per : act (delta (29*L) ^ k) u = 0)
    (small : ∀ i < n, |u i| ≤ tiny t) :
    ∃ a c : Seq ℝ, u = a + c ∧ act (delta Z ^ k) a = 0 ∧ Repeats 29 c := by
  have p := h.positive
  have budget := stencil_budget (by decide : (29:ℕ).factorial ≤ 2^103) L (9344*t)
  have cut : (2:ℝ)^(103*(9344*t)+4)*tiny t ≤ 2^(650000*t) := by
    unfold tiny
    rw [← div_eq_mul_inv,div_le_iff₀ (by positivity),← pow_add]
    exact r_two_le (by omega)
  have smallE := op_small budget h.test_vand small cut
  have low : delta L ^ k ∣ stencil 29 (9344*t) L := stencil_order h.fine_order.ge
  have high : stencil 29 (9344*t) L ∣ delta Z ^ k :=
    stencil_period h.fine_order.le h.base h.factors
  have v := op_truncate h f per ((pow_dvd_pow_of_dvd (delta_one L) k).trans low)
    smallE (by positivity) (stride_margin p)
  rw [pow_one] at v
  have c1 : (2:ℝ)^k * tiny t ≤ 2^k := by
    apply mul_le_of_le_one_right (by positivity)
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have smallH := op_small ((Budget.diff 29).pow k) h.test_delta small c1
  have d := op_truncate h f per (pow_dvd_pow_of_dvd (delta_one 29) k)
    smallH (by positivity) (step_margin h)
  exact collapse h.short h.prime h.order low high h.base per f v d
    (fun i hi => smallE _ (hi.trans_le (Nat.le_add_right _ _))) (integer_gap p h.index)

theorem mode (h : Setup t s k L Z n)
    (f : Plain k (u - liftZ g))
    (near : ∀ i < n, |u i| ≤ 1/2) (hs : (∑ i ∈ range n, u i ^ 2) ≤ 2^(100*t)) :
    (∀ i < n, |u i| ≤ tiny t) ∧
    ∃ a c : Seq ℝ, (∀ i < n, u i = a i + c i) ∧
      act (delta Z ^ k) a = 0 ∧ Repeats 29 c := by
  have small := exact_sup h f near hs
  obtain ⟨U,G,eq,_,fg,recU⟩ := make_global h f small
  obtain ⟨a,c,e,ha,hc⟩ := mode_global h fg recU
    (by intro i hi; rw [eq i hi]; exact small i hi)
  exact ⟨small,a,c,fun i hi => (eq i hi).symm.trans (congrFun e i),ha,hc⟩

end

end Symmetry
