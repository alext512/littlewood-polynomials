import LocalXII.NetEstimate

namespace LocalXII
open Polynomial Finset
noncomputable section

namespace Sampling
open scoped Classical
variable {d n r m k j i u q b t a h v : ℕ} {p : ℂ[X]} {x y : ℝ}

def ShortTurn (b : ℕ) (z : ℂ) := z ≠ 1 ∧ ∃ k, 0 < k ∧ k ≤ b ∧ z^k = 1

variable {α : Type} {S : Finset α} {χ w : α → ℂ} {c : ℂ}

theorem averaged (a : α) (ha : a ∉ S) (hx : χ a ≠ 1) (zero : (χ a)^k = 1) (j : ℕ) :
    ∑ t ∈ range k, (c + ∑ z ∈ insert a S, w z * (χ z)^(j+t)) =
      (k:ℂ)*c + ∑ z ∈ S, (w z * ∑ t ∈ range k, χ z ^ t) * (χ z)^j := by
  have vanish : ∑ t ∈ range k, χ a ^ t = 0 := by
    rw [geom_sum_eq hx,zero,sub_self,zero_div]
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,sum_comm]
  congr 1
  have sw (z : α) :
      ∑ t ∈ range k, w z * χ z ^ (j+t) = (w z * ∑ t ∈ range k, χ z ^ t) * χ z ^ j := by
    rw [mul_sum,sum_mul]
    exact sum_congr rfl fun t _ => by rw [pow_add]; ring
  simp only [sw,sum_insert ha,vanish,mul_zero,zero_mul,zero_add]

theorem isolate (turns : ∀ z ∈ S, ShortTurn b (χ z))
    (h : ∀ j ≤ b*S.card, ‖c + ∑ z ∈ S, w z * χ z ^ j‖ ≤ x) : ‖c‖ ≤ x := by
  induction S using Finset.induction_on generalizing c x w with
  | empty => simpa using h 0 (by simp)
  | @insert a S ha ih =>
    obtain ⟨hx,k,hk,bk,zero⟩ := turns a (mem_insert_self ..)
    have h' (j : ℕ) (hj : j ≤ b*S.card) :
        ‖(k:ℂ)*c + ∑ z ∈ S, (w z * ∑ t ∈ range k, χ z ^ t)*χ z ^ j‖ ≤ k*x := by
      rw [← averaged a ha hx zero]
      apply (norm_sum_le _ _).trans
      rw [show (k:ℝ)*x = ∑ _ ∈ range k, x by simp]
      refine sum_le_sum fun t ht => h (j+t) ?_
      have := mem_range.mp ht
      rw [card_insert_of_not_mem ha,mul_add,mul_one]
      omega
    have step := ih (fun z hz => turns z (mem_insert_of_mem hz)) h'
    rw [norm_mul,Complex.norm_natCast] at step
    exact le_of_mul_le_mul_left step (by positivity)

end Sampling

end
end LocalXII
