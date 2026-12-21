import Arithmetic.Sample
import Symmetry.Extension

/-! Only the integral correction is prolonged. No assumptions on the
given row outside its original interval are needed. -/
namespace Arithmetic
open Finset Polynomial
open Symmetry (act liftZ)
noncomputable section

variable {n b D : ℕ} {u : ℕ → ℝ} {g : ℕ → ℤ} {P A : ℤ[X]} {η : ℝ}

theorem Tiny.local_kill (h : Tiny P A D) (hu : Recurs n (P.map toReal) (u-liftZ g))
    (small : ∀ i < n, |u i| ≤ η) (pos : 0 ≤ η) (slack : ((D:ℝ)+1)*η < 1)
    (b x : ℕ) (hx : x+(expand ℤ b A).natDegree < n) :
    act (expand ℤ b A) g x = 0 := by
  rw [natDegree_expand] at hx
  have he := h.action hu hx
  unfold liftZ at he
  rw [← stretch_action,Symmetry.act_minus,Pi.sub_apply,
    Symmetry.act_cast,sub_eq_zero] at he
  have hw : |act (expand ℤ b A) u x| < 1 := by
    rw [stretch_action]
    refine lt_of_le_of_lt (h.cost.at_index pos ?_) slack
    intro j hj
    rw [zero_add]
    exact small _ ((Nat.add_le_add_left (Nat.mul_le_mul_right _ hj) _).trans_lt hx)
  have := Symmetry.int_vanish ⟨_,he⟩ hw
  rw [he] at this
  exact Int.cast_eq_zero.mp this

theorem zero_all (ha : A.Monic) (h : act A g = 0)
    (start : ∀ i < A.natDegree, g i = 0) : g = 0 := by
  funext i
  change g i = 0
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hi : i < A.natDegree
    · exact start _ hi
    let x := i - A.natDegree
    have hx : x + A.natDegree = i := Nat.sub_add_cancel (by omega)
    have he : act A g x = 0 := congrFun h x
    rw [Symmetry.act_range _ _ _ (Nat.lt_succ_self _),Finset.sum_range_succ,ha.coeff_natDegree,
      Int.cast_one,one_mul,hx,sum_eq_zero,zero_add] at he
    · exact he
    · intro j hj
      have := mem_range.mp hj
      rw [ih _ (by omega),mul_zero]

theorem Tiny.prolong (h : Tiny P A D) (hu : Recurs n (P.map toReal) (u-liftZ g))
    (small : ∀ i < n, |u i| ≤ η) (pos : 0 ≤ η) (slack : ((D:ℝ)+1)*η < 1)
    (hn : D + D*(D+1) ≤ n) :
    ∃ G : ℕ → ℤ, (∀ i < n, G i = g i) ∧ act A G = 0 ∧
      ∀ b ≤ D+1, act (expand ℤ b A) G = 0 := by
  have hk := h.local_kill hu small pos slack
  let G := Symmetry.prolong A n g
  have h0 : ∀ i < n, G i = g i := fun _ hi => Symmetry.prolong_start _ hi
  have hg : act A G = 0 := Symmetry.prolong_kill h.lead (by simpa only [expand_one] using hk 1)
  refine ⟨G,h0,hg,?_⟩
  intro b hb
  apply zero_all h.lead
  · rw [Symmetry.act_swap,hg,Symmetry.act_nil]
  intro i hi
  have hw : i + (expand ℤ b A).natDegree < n := by
    rw [natDegree_expand]
    exact (Nat.add_lt_add_of_lt_of_le (hi.trans_le h.degree) (Nat.mul_le_mul h.degree hb)).trans_le hn
  rw [Symmetry.act_agree h0 hw]
  exact hk _ _ hw

end
end Arithmetic
