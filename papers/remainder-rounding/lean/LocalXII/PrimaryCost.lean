import LocalXII.BlockD
import XII.Prices
import F167.Formula

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Inner
open XII SignReserve Filter
open scoped Classical
variable {n k d s : ℕ} {A δ : ℝ} {H : ℤ[X]} {W : ℝ[X]} {L G : ℤ[X]}

def bill (n k s : ℕ) :=
  total n k s - XII.copies n k s * Real.log n + overhead (XII.copies n k s) +
    ((XII.copies n k s:ℝ)+2)*Real.log s

theorem charge (h : XII.Range n k) (D : ℕ) (hs : 0 < s) :
    Real.log (priceAt (XII.copies n k) n D s) ≤ bill n k s := by
  have hn := h.npos
  have hx := key_pos (XII.copies n k) D s
  have hm := h.pay (copies_le_raised n k) D hs
  rw [priceAt,← Nat.cast_prod,← key,Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,
    Real.log_div (by positivity) (by positivity),Nat.cast_add,Nat.cast_one]
  unfold bill overhead
  linarith

theorem first_bill (h : Mild n k A) : bill n k 1 ≤ 0 := by
  have hk : (1:ℝ) ≤ k := by exact_mod_cast h.pos
  have hl : Real.log k ≤ XII.level k := Real.log_le_log (by linarith) (by linarith)
  rw [bill,copies_one,overhead,Nat.cast_one,Real.log_one,mul_zero,add_zero,
    max_eq_right hk,Real.log_mul (by norm_num) (by linarith)]
  have he : Real.log 6 + Real.log k ≤ 6 + XII.level k :=
    add_le_add (Real.log_le_self (by norm_num)) hl
  have hh := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) k)
  linarith only [hh,h.one_bound,
    mul_le_mul_of_nonneg_right h.loose (Nat.cast_nonneg (α:=ℝ) k),hk]

theorem bills (h : Mild n k A) (hs : s ∈ Icc 1 (length k)) :
    bill n k s ≤ (300+32*A)*XII.level k := by
  obtain ⟨hs,hd⟩ := mem_Icc.mp hs
  have hA := h.cheb.pos
  have he := level_pos h.pos
  have hl : Real.log s ≤ 24*XII.level k := by
    refine (Real.log_le_log (by exact_mod_cast hs : (0:ℝ)<s)
      (by exact_mod_cast hd : (s:ℝ) ≤ length k)).trans ?_
    rw [length,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,Real.log_pow]
    change _ * XII.level k ≤ _
    exact mul_le_mul_of_nonneg_right (by norm_num) he.le
  by_cases e : s = 1
  · subst s; exact (first_bill h).trans (by positivity)
  have reduced : bill n k s = budget n k s := by rw [budget,raised_of_ne e]; rfl
  rw [reduced]
  by_cases hp : IsPrimePow s
  · rcases Nat.eq_zero_or_pos (XII.b n k s) with hb|hb
    · exact h.pure_free hp hb hl
    exact h.pure_forced hp hb hl
  by_cases hu : ∃ P Q, XII.Pair P Q ∧ s = P*Q
  · obtain ⟨P,Q,hh,rfl⟩ := hu
    exact h.pair_budget hh hl
  have hm : ¬Mixed n k s := by
    rintro ⟨P,Q,hh,hq,_⟩
    exact hu ⟨_,_,hh,hq⟩
  rw [budget,raised_of_ne e,XII.copies,if_neg e,if_neg hp,if_neg hm,Nat.cast_zero,overhead_zero]
  linarith [total_many n k hs e hp hu,mul_pos hA he]

theorem price_control (h : Mild n k A) :
    amplitude (XII.copies n k) n (length k) ≤ (2*(k:ℝ))^pricePower A := by
  have hk := h.pos
  rw [amplitude_spec]
  refine ⟨one_le_pow₀ (by exact_mod_cast (show 1 ≤ 2*k by omega)),?_⟩
  intro s hs
  rw [← Real.log_le_log_iff (price_pos h.npos _ _ (mem_Icc.mp hs).1) (by positivity),Real.log_pow]
  exact ((charge h.toRange _ (mem_Icc.mp hs).1).trans (bills h hs)).trans
    (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (level_pos hk).le)

end Inner

end
end LocalXII
