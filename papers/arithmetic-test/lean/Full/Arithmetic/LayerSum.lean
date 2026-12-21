import Arithmetic.NaturalWaves
import Arithmetic.BetaBound

/-! Adding back a solution at the original padding leaves every
coefficient above that padding unchanged. -/
namespace Arithmetic.Harmonic
open Finset Polynomial
open scoped Classical
noncomputable section

variable {D : ℕ} {f p : ℕ → ℕ} {g : ℕ → ℤ}
variable {c : Coeffs D (multiplicities g)} {t : Root D}

def combine (c : Coeffs D (multiplicities g)) (d : Coeffs D p) :
    Coeffs D (levels g p) :=
  fun t i => padded (levels g p) c t i + padded (levels g p) d t i

theorem combined_component (c : Coeffs D (multiplicities g)) (d : Coeffs D p)
    (t : Root D) :
    component (combine c d) t = component c t + component d t := by
  calc
    _ = component (padded (levels g p) c) t + component (padded (levels g p) d) t := by
      simp only [combine,component,_root_.map_add,add_mul,sum_add_distrib]
    _ = _ := by
      rw [padded_component c t (show multiplicities g t.1 ≤ levels g p t.1 from le_max_right _ _),
          padded_component d t (show p t.1 ≤ levels g p t.1 from le_max_left _ _)]

theorem combined_values (c : Coeffs D (multiplicities g)) (d : Coeffs D p) (x : ℤ) :
    continuation (combine c d) x = continuation c x + continuation d x := by
  simp only [continuation,combined_component,eval_add,mul_add,sum_add_distrib]

theorem unchanged (c : Coeffs D (multiplicities g)) (d : Coeffs D p)
    {i : ℕ} (hi : p t.1 ≤ i) :
    (component (combine c d) t).coeff i = (component c t).coeff i := by
  have he := coeff_eq_zero_of_degree_lt ((component_lt d t).trans_le
    (WithBot.coe_le_coe.mpr hi))
  rw [combined_component,coeff_add,he,add_zero]

theorem same_beta (c : Coeffs D (multiplicities g)) (d : Coeffs D p)
    (ht : p t.1 < levels g p t.1) :
    beta (combine c d) t = beta (padded (levels g p) c) t := by
  unfold beta
  rw [unchanged c d (Nat.le_sub_one_of_lt ht),
    padded_component c t (show multiplicities g t.1 ≤ levels g p t.1 from le_max_right _ _)]

theorem Expanded.with_padding (hc : Expanded (intSeq g) c) (p : ℕ → ℕ) :
    Expanded (intSeq g) (padded (levels g p) c) :=
  hc.pad fun _ _ => le_max_right _ _

end
end Arithmetic.Harmonic
