import Sw.Trim
import Symmetry.Extension

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Symmetry

variable {A : ℤ[X]} {c : ℝ} {M k n L b : ℕ} {u : Seq ℝ} {g : Seq ℤ}

theorem dilate (A : ℤ[X]) (u : Seq ℝ) (i b : ℕ) :
    act (A.comp (X^b)) u i = act A (fun j => u (i+j*b)) 0 := by
  induction A using Polynomial.induction_on' with
  | add G F hg hf => rw [add_comp,act_add,act_add,Pi.add_apply,Pi.add_apply,hg,hf]
  | monomial n a =>
    rw [act_mono,← C_mul_X_pow_eq_monomial,mul_comp,C_comp,pow_comp,X_comp,←pow_mul,
      C_mul_X_pow_eq_monomial,act_mono,Nat.zero_add,Nat.mul_comm b n]

theorem budget_dilated (h : Budget A c) (b : ℕ) : Budget (A.comp (X^b)) c := by
  refine ⟨h.pos,?_⟩
  intro m u hm e i
  rw [dilate]
  exact h.estimate hm (fun j => e _) _

theorem order_dilated (h : delta 1 ^ k ∣ A) (b : ℕ) : delta 1 ^ k ∣ A.comp (X^b) := by
  obtain ⟨R,rfl⟩ := h
  rw [mul_comp,pow_comp,delta,sub_comp,pow_one,X_comp,one_comp]
  simpa only [delta,pow_one] using dvd_mul_of_dvd_left
    (pow_dvd_pow_of_dvd (delta_one b) k) (R.comp (X^b))

theorem fill {R : Type} [CommRing R] {w : Seq R}
    (m : A.Monic) (test : act A w = 0) (first : ∀ i < A.natDegree, w i = 0) : w = 0 := by
  funext i
  change w i = 0
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rcases lt_or_ge i A.natDegree with l|l
    · exact first i l
    have e := congrFun test (i-A.natDegree)
    rw [act_range A w _ (Nat.lt_succ_self _),sum_range_succ,m.coeff_natDegree,
      Int.cast_one,one_mul,Nat.sub_add_cancel l,sum_eq_zero,zero_add] at e
    · exact e
    · intro j hj
      have := mem_range.mp hj
      rw [ih _ (by omega),mul_zero]

theorem prolong_tests (s : Stencil k L A)
    (f : Plain k (u - liftZ g)) (small : ∀ i < n, |u i| ≤ c)
    (pc : 0 ≤ c) (slack : L*c < 1) (wide : L*(L+1)+L ≤ n) :
    ∃ U : Seq ℝ, ∃ G : Seq ℤ,
      (∀ i < n, U i = u i) ∧ (∀ i < n, G i = g i) ∧ Plain k (U - liftZ G) ∧
        ∀ b : ℕ, 0 < b → b ≤ L+1 → act (A.comp (X^b)) U = 0 := by
  let G := prolong A n g
  have eq : act A G = 0 := prolong_kill s.top (zero_stencil f s.order s.budget small pc slack)
  have eg : ∀ i < n, G i = g i := fun _ h => prolong_start _ h
  refine ⟨u - liftZ g + liftZ G,G,?_,eg,by rwa [add_sub_cancel_right],?_⟩
  · intro j hj
    simp [liftZ,eg j hj]
  intro b _ lb
  let P := A.comp (X^b)
  have w : P.natDegree ≤ L*(L+1) := by
    unfold P
    rw [natDegree_comp,natDegree_X_pow]
    exact Nat.mul_le_mul s.width.le lb
  have on : ∀ i, i+P.natDegree < n → act P g i = 0 :=
    zero_stencil f (order_dilated s.order b) (budget_dilated s.budget b) small pc slack
  have zz : act P G = 0 := by
    apply fill s.top
    · rw [act_swap,eq,act_nil]
    intro i hi
    have h : i+P.natDegree < n := by have := s.width; omega
    rw [act_agree eg h,on i h]
  rw [act_plus,act_kill (order_dilated s.order b) f,zero_add]
  change act P (fun i => (G i:ℝ)) = 0
  rw [act_cast,zz]
  funext i
  simp

end
end Shortest.Frequency
