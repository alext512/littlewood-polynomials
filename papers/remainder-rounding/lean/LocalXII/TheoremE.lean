import LocalXII.ScaledE
import LocalXII.GapE

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

open SignReserve
namespace Spec

variable {n k : ℕ} {L : ℤ[X]} {mode : Option ℤ}

def required (k d n : ℕ) : ℝ := max ((2*k:ℝ)^4716 * B n k) ((2*d:ℝ)^4716)

theorem log_guard (hk : 0 < k) {d : ℕ} (long : required k d n ≤ n) :
    (k:ℝ) ≤ (Real.log n)^2 := by
  have large := inflate (n:=n) (a:=2100) hk (le_trans (le_max_left _ _) long)
  have pay : Z n k ≤ n := (le_mul_of_one_le_left
    (zero_le_one.trans (Z_one n hk).le)
    (one_le_pow₀ (by exact_mod_cast (show 1 ≤ 2*k by omega)))).trans large
  have le := Real.log_le_log (show 0 < Z n k from Real.exp_pos _) pay
  rw [Z,Real.log_exp] at le
  exact (Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) k)).symm.le.trans
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) ((sqrt_rate n k).trans le) 2)

set_option exponentiation.threshold 5000 in
/-- The existence statement of Part E, with a specific absolute exponent. -/
theorem theorem_five (hk : 0 < k) (cond : k < T n)
    (rel : Relation L (k+1)) (sg : RightSign mode k) (long : required k L.natDegree n ≤ n) :
    ∃ f, Result n k mode f := by
  obtain ⟨len,deg⟩ := max_le_iff.mp long
  have d := (Nat.succ_pos k).trans_le (length_min rel)
  have lower : (2*L.natDegree)^4716 ≤ n := by exact_mod_cast deg
  have h : 0 < 2*L.natDegree := by omega
  exact scaled hk cond rel sg (inflate (a:=2100) hk len)
    ((Nat.pow_le_pow_right h (by decide : 100 ≤ 4716)).trans lower)

theorem both (hk : 0 < k) (cond : k < T n)
    (rel : Relation L (k+1)) (long : required k L.natDegree n ≤ n) :
    ∃ f g : ℕ → ℤ,
      (∀ i < n, Bit (f i) ∧ Bit (g i)) ∧ Exactly k (pack n f) ∧ Exactly k (pack n g) ∧
      Sym n ((-1:ℤ)^k) f ∧ ¬Sym n 1 g ∧ ¬Sym n (-1) g := by
  obtain ⟨f,h⟩ := theorem_five hk cond rel (mode:=some ((-1:ℤ)^k))
    (fun _ e => (Option.some.inj e).symm) long
  obtain ⟨g,l⟩ := theorem_five hk cond rel (mode:=none) (fun _ e => nomatch e) long
  exact ⟨f,g,fun i hi => ⟨h.bits i hi,l.bits i hi⟩,h.exactOrder,l.exactOrder,h.reflection,l.reflection⟩

end Spec

end
end LocalXII
