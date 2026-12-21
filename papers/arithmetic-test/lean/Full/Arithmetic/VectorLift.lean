import Arithmetic.VectorClass

/-! Lift a single component by pairs of reflected sites and one central site. -/
namespace Arithmetic.Component
open Finset Polynomial
noncomputable section

variable {l J : ℕ} {v : ℕ → ℤ}

def representative (l J : ℕ) (v : ℕ → ℤ) : ℤ[X] :=
  let B := wordPoly ℤ J (select l J v)
  B + reflect l B + C (middle l J v) * X^(l/2)

theorem fits (hl : J-1 ≤ l) (v : ℕ → ℤ) : (representative l J v).natDegree ≤ l := by
  have hb := (word_degree J (select l J v)).trans hl
  exact (natDegree_add_le _ _).trans (max_le
    ((natDegree_add_le _ _).trans (max_le hb (reflect_le hb)))
    ((natDegree_C_mul_X_pow_le _ _).trans (by omega)))

theorem central (l J : ℕ) (v : ℕ → ℤ) :
    reflect l (C (middle l J v) * X^(l/2)) = C (middle l J v) * X^(l/2) := by
  by_cases he : l%2 = 0
  · ext i
    rw [coeff_reflect,coeff_C_mul_X_pow,coeff_C_mul_X_pow]
    by_cases h : i ≤ l
    · rw [revAt_le h]
      split_ifs <;> first | rfl | omega
    · rw [revAt_eq_self_of_lt (by omega)]
  · rw [middle,if_neg he,_root_.map_zero,zero_mul,reflect_zero]

theorem fixed (l J : ℕ) (v : ℕ → ℤ) :
    reflect l (representative l J v) = representative l J v := by
  unfold representative
  dsimp only
  rw [reflect_add,reflect_add,central]
  have h (B : ℤ[X]) : reflect l (reflect l B) = B := by
    ext i
    rw [coeff_reflect,coeff_reflect,revAt_invol]
  rw [h,add_comm (reflect l _)]

theorem representation (hj : 0 < J) (hl : J-1 ≤ l)
    (hv : ∀ i < J, v (flip l J i) = v i) :
    wordPoly ℤ J (shifted l J v) = wordPoly ℤ J (select l J v) +
      wordPoly ℤ J (fun i => select l J v (flip l J i)) +
        C (middle l J v) * X^((l/2)%J) := by
  have ha : (l/2)%J ∈ range J := mem_range.mpr (Nat.mod_lt _ hj)
  have he := sum_ite_eq' (range J) ((l/2)%J) (fun i => C (middle l J v) * X^i)
  rw [if_pos ha] at he
  rw [← he,wordPoly,wordPoly,wordPoly,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rw [vector_split hl v hv (mem_range.mp hi),_root_.map_add,_root_.map_add,add_mul,add_mul]
  split <;> simp

theorem agrees (hj : 0 < J) (hl : J-1 ≤ l)
    (hv : ∀ i < J, v (flip l J i) = v i) :
    ones ℤ J ∣ wordPoly ℤ J v - representative l J v := by
  have hs : ones ℤ J ∣ wordPoly ℤ J v - wordPoly ℤ J (shifted l J v) :=
    (same_class hj).mpr ⟨v (((l-J)/2)%J),fun i _ => by rw [shifted,sub_sub_cancel]⟩
  have he := cyclic hj hl (select l J v)
  have hm : ones ℤ J ∣ C (middle l J v) * X^((l/2)%J) - C (middle l J v) * X^(l/2) := by
    rw [← product_ones hj,list_dvd_iff divisor_pos]
    intro d hd z hz
    obtain ⟨_,h⟩ := (Nat.mem_divisors.mp (mem_erase.mp hd).2).1
    have hh : z^J = 1 := by rw [h,pow_mul,hz.pow_eq_one,one_pow]
    rw [_root_.map_sub,map_mul,map_mul,map_pow,map_pow,aeval_X,pow_mod hh,sub_self]
  rw [representation hj hl hv] at hs
  convert dvd_add (dvd_sub hs he) hm using 1
  unfold representative
  dsimp only
  ring

theorem one_component (hj : 0 < J) (hl : J-1 ≤ l) (G : ℤ[X]) (r : Bool)
    (hg : r = true → ClassMirror (ones ℤ J) G l) :
    ∃ B, B.natDegree ≤ l ∧ ones ℤ J ∣ G - B ∧ (r = true → reflect l B = B) := by
  by_cases hr : r = true
  · obtain ⟨v,hv,he⟩ := vector hj hl G (hg hr)
    exact ⟨_,fits hl v,by simpa using dvd_add hv (agrees hj hl he),fun _ => fixed _ _ _⟩
  · obtain ⟨v,hv⟩ := represents hj G
    exact ⟨_,(word_degree J v).trans hl,hv,fun h => (hr h).elim⟩

end
end Arithmetic.Component
