import Sw.TrimTests
import Sw.LeanSites
import Sw.LemmaFour
import Sw.LemmaFive

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Refinement
open Sieve
set_option exponentiation.threshold 6000000

variable {v : Tag} {p i j d k n r a b c m t β W M D R : ℕ} {s : Frame}
variable {F A S Z : ℤ[X]} {w : Symmetry.Seq ℝ}

open Symmetry Reflection
variable {u U : Seq ℝ} {E : Finset ℕ} {f : Word}

open Criteria

theorem meets_both (h : r ≤ 168781723) (hn : 2^61181 ≤ n)
    (b : Bool) (x : AlignedWith (basket frame3 (r+1)) (r+1) n w A)
    (Q : ℕ) :
    Meets (readTable b n (r+1)) Q (traceAt w n) (valuesOf A n) := by
  intro a c
  obtain ⟨p,U,g,e⟩ := table_phase (Nat.succ_pos r) (Nat.succ_le_succ h) hn a
    (read_columns b n _) c
  refine ⟨p,?_⟩
  have t := x U e
  rw [←Fin.sum_univ_eq_sum_range] at t
  exact Eq.trans (sum_congr rfl fun i _ => by rw [g, mul_comm]; rfl) t

theorem on_powers (x : AlignedWith (basket s k) k n w A) :
    Agrees (naturalTable n k) (traceAt w n) (valuesOf A n) := by
  intro i
  have h : act ((X-1)^k) (fun j => (j:ℝ)^i.val) = 0 := by
    simpa only [Plain,delta,pow_one] using power_order i.isLt
  have t := x _ (act_kill (dvd_mul_right _ (basket s k)) h)
  simp only [←Fin.sum_univ_eq_sum_range,sub_mul,sum_sub_distrib,sub_eq_zero] at t
  simp only [reading,traceAt,naturalTable,valuesOf,Int.cast_sum,
    Int.cast_mul,Int.cast_pow,Int.cast_natCast]
  exact t

theorem polynomial_at (l : A.natDegree < n) :
    poly n (extendFin (valuesOf A n)) = A := by
  trans poly n A.coeff
  · unfold poly Obstruction.polynomial
    refine sum_congr rfl fun i hi => ?_
    rw [extendFin,dif_pos (mem_range.mp hi)]
    rfl
  exact poly_recover l

theorem anti_both (h : WithReflection n r A w) (odd : Odd r) :
    Anti (traceAt w n) ∧ Anti (valuesOf A n) := by
  constructor
  · intro j
    rw [traceAt,traceAt,rev_val]
    simpa only [odd.neg_one_pow,neg_one_mul] using (h _ j.isLt).2
  intro j
  rw [valuesOf,valuesOf,rev_val]
  simpa only [odd.neg_one_pow,neg_one_mul] using (h _ j.isLt).1

end Refinement

end
end Shortest.Frequency
