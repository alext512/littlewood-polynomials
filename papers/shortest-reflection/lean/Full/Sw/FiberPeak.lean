import Sw.FiberBasis

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Fibers
open Rays

variable {p j d m i h a n b k : ℕ} {u : Word} {A B : ℤ[X]} {ζ : ℂ}

open Edge
open scoped ComplexConjugate
variable {y w : ℕ → ℂ}

theorem proj_bound (hp : 0 < p) (h : i < p*m) {R : ℝ} (l : ∀ x < p*m, ‖y x‖ ≤ R) :
    ‖project p m y i‖ ≤ 2*R := by
  have pm : 0 < m := by by_contra! h'; rw [Nat.eq_zero_of_le_zero h',mul_zero] at h; omega
  have a : ‖avg p m y (i%m)‖ ≤ R := by
    rw [avg,norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity)]
    apply (norm_sum_le _ _).trans
    apply (sum_le_sum (s:=range p) (fun j hj => l _ (node pm (Nat.mod_lt i pm) (mem_range.mp hj)))).trans
    rw [sum_const,card_range,nsmul_eq_mul,mul_comm]
  rw [project,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (l i h) a)

theorem peak (hp : Nat.Prime p) (e : m=p^j) (u : Word) (h : i < p*m)
    {R : ℝ} (pos : 0 ≤ R) (l : ∀ x < m*(p-1), ‖integral (differences p m u) x‖ ≤ R) :
    ‖project p m (integral u) i‖ ≤ 2*R := by
  have z := Complex.isPrimitiveRoot_exp (p*m) (Nat.zero_lt_of_lt h).ne'
  rw [←unique_projection hp e z _ _ (erase_last hp e z u) h]
  apply proj_bound hp.pos h
  intro x hx
  rcases lt_or_ge x (m*(p-1)) with g|g
  · exact l _ g
  have room : m*(p-1) + m = p*m := by rw [←Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by have := hp.pos; omega : 1 ≤ p),Nat.mul_comm]
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le g
  rw [integral,final_zero _ (by omega),Int.cast_zero,norm_zero]
  exact pos

end Fibers

end
end Shortest.Frequency
