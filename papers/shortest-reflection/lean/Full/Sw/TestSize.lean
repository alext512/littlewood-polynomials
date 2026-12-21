import Sw.LemmaFive

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Symmetry
namespace Criteria

variable {n m k Q d L r : ℕ} {u w : Biased.Bias n} {x g : Fin n → ℤ}
  {V : Biased.Table n k}

def paperQ : ℕ := 2^(62000*168781725)
def NormQ (Q : ℕ) : Prop := lg Q = 62000*168781725

theorem paper_modulus : NormQ paperQ := by
  rw [NormQ,paperQ,lg_bin]
  norm_num

theorem NormQ.two (e : NormQ Q) : 2 ≤ Q := by
  by_contra! h
  have a : lg Q ≤ lg 2 := lg_le h.le
  rw [e,lg_two] at a
  norm_num at a

theorem NormQ.budget (e : NormQ Q) (h : k ≤ 168781724) :
    1+((168781724:ℕ):ℝ)*lg Q < 2^73 ∧ (k:ℝ)*Real.log Q ≤ 2^73 := by
  rw [e]
  refine ⟨by norm_num,?_⟩
  have z := (div_eq_iff log2pos.ne').mp (show Real.log Q / Real.log 2 = 62000*168781725 from e)
  rw [z]
  have hk : (k:ℝ) ≤ 168781724 := by exact_mod_cast h
  refine (mul_le_mul hk (mul_le_mul_of_nonneg_left real_two.2.le
    (by norm_num : (0:ℝ) ≤ 62000*168781725)) (by have := log2pos; positivity) (by norm_num)).trans ?_
  norm_num

theorem NormQ.width (e : NormQ Q) (h : k ≤ 168781724)
    (pn : 2 ≤ n) (hn : n ≤ 2^61182) : 2*n^(k+1) < Q := by
  by_contra! bad
  have b := lg_le bad
  rw [e,lg_mul (by decide) (by positivity),lg_two,lg_pow] at b
  have a : lg n ≤ 61182 := (lg_le hn).trans ((lg_bin _).le.trans (by norm_num))
  have p : (k:ℝ)+1 ≤ 168781725 := by exact_mod_cast Nat.succ_le_succ h
  push_cast at b
  linarith only [b,mul_le_mul p a (lg_pos _) (by norm_num)]

theorem NormQ.whole (e : NormQ Q) (h : k ≤ 168781724)
    (pn : 2 ≤ n) (hn : n ≤ 2^61182) :
    ∀ j, 2 * ∑ i, |naturalTable n k i j| < (Q:ℤ) := by
  intro j
  have z : 2*((n^(k+1):ℕ):ℤ) < Q := by exact_mod_cast e.width h pn hn
  exact lt_trans (mul_lt_mul_of_pos_left (power_budget pn k j) (by decide)) z

theorem NormQ.folded (e : NormQ Q) (h : k ≤ 168781724)
    (pn : 2 ≤ m+m) (hn : m+m ≤ 2^61182) :
    ∀ j, 2 * ∑ i, |halfV (-1) (naturalTable (m+m) k) i j| < (Q:ℤ) :=
  fun j => lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (half_cost (Or.inr rfl) _ _) (by decide)) (e.whole h pn hn j)

end Criteria

end
end Shortest.Frequency
