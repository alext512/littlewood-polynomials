import LocalXII.AdviceCursor

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Advice
open SignReserve Spec Resources
variable {n d k u v b w a c i j : ℕ} {L G : ℤ[X]} {mode : Option ℤ}

theorem totals (k : ℕ) (t : Tape w) (i : ℕ) (j : Fin (k+1)) :
    (scan k t i).col j = ∑ r ∈ range i, digit t r * (r.choose j:ℤ) := by
  induction i with
  | zero => simp [scan]
  | succ i ih => simp only [scan,next,ih,pascal,Finset.sum_range_succ]

theorem live (k : ℕ) (t : Tape w) (i : ℕ) :
    (scan k t i).live = true ↔ ∃ z < i, digit t z ≠ 0 := by
  induction i with
  | zero => simp [scan]
  | succ i ih =>
    simp only [scan,next,Bool.or_eq_true,ih,decide_eq_true_eq]
    constructor
    · rintro (⟨z,hz,h⟩|ne)
      · exact ⟨z,by omega,h⟩
      · exact ⟨i,by omega,ne⟩
    · rintro ⟨z,hz,h⟩
      by_cases e : z = i
      · exact Or.inr (e ▸ h)
      · exact Or.inl ⟨z,by omega,h⟩

theorem accept_iff (k : ℕ) (t : Tape w) : accept k t = true ↔ Relation (decode t) (k+1) := by
  rw [← check_exact]
  simp only [accept,Bool.and_eq_true,live,List.all_eq_true,List.mem_finRange,decide_eq_true_eq,
    true_implies,check,List.any_eq_true,List.mem_range,totals,moment]
  exact and_congr_right fun _ => ⟨fun h j hj => h ⟨j,hj⟩,fun h j => h j j.isLt⟩

theorem size (k : ℕ) (t : Tape w) (i : ℕ) (j : Fin (k+1)) :
    (scan k t i).row j ≤ 2^i ∧ |(scan k t i).col j| ≤ (2:ℤ)^i := by
  induction i generalizing j with
  | zero =>
    simp only [scan,pow_zero]
    split <;> norm_num
  | succ i ih =>
    simp only [scan,next,pow_succ]
    constructor
    · unfold ahead
      split
      · have : 0 < 2^i := by positivity
        omega
      · exact (Nat.add_le_add (ih _).1 (ih _).1).trans (by omega)
    · apply (abs_add _ _).trans
      have one : |digit t i| ≤ 1 := by rcases alphabet t i with e|e|e <;> simp [e]
      have h : ((scan k t i).row j:ℤ) ≤ 2^i := by exact_mod_cast (ih j).1
      rw [abs_mul,Int.abs_natCast]
      have b := mul_le_mul_of_nonneg_right one (Int.natCast_nonneg ((scan k t i).row j))
      linarith [(ih j).2]

end Advice

end
end LocalXII
