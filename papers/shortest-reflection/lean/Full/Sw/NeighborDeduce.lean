import Sw.NeighborExtend

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Neighbor
open Symmetry

variable {L n k q d e p i j b t G D h : ℕ} {a : Seq ℂ}
  {m μ : ℕ → ℕ} {s : Finset ℕ} {H : ℝ}

open Real

theorem upper_log {b : ℕ} (h : d ≤ 2^b) :
    log d ≤ (b:ℝ)*log 2 := by
  have t := (lg_le h).trans (lg_bin _).le
  exact (div_le_iff₀ log2pos).mp t

theorem lower_log {b : ℕ} (h : 2^b ≤ n) :
    (b:ℝ)*log 2 ≤ log n := (le_div_iff₀ log2pos).mp ((lg_bin _).ge.trans (lg_le h))

theorem log_term (b : ℕ) {t : ℕ} (l : b ≤ 2^t) :
    log (6*(max 1 b:ℕ)) ≤ 2 + (t:ℝ)*log 2 := by
  have z := (LogTest.integer (d:=6) (j:=2) (by decide) (by decide)).natural
    (l:=1) (u:=2) (by decide +kernel) (by decide +kernel)
  simp only [Nat.cast_ofNat] at z
  have v := le_max_left 1 b
  rw [Real.log_mul (by norm_num) (by positivity)]
  exact add_le_add z.2.le (upper_log (max_le (one_le_pow₀ (by decide)) l))

def Target (L n d : ℕ) (μ : ℕ → ℕ) (H low slope : ℝ) : Prop :=
  let b := μ d - 1
  H + (b:ℝ)*(log n - log (6*(max 1 b:ℕ))) - μ d*log d ≤
    total L d μ / d.totient ∧
  low*v μ d ≤ (low+slope*b)*d.totient ∧
  (low+slope*b)*d.totient ≤ total L d μ

theorem deduce {lo slope : ℝ} (pos : 0 < d) (live : 0 < μ d)
    (floor : lo ≤ H - log d) (step : lo ≤ slope)
    (rise : slope ≤ log n - log (6*(max 1 (μ d-1):ℕ)) - log d)
    (h : H + ((μ d-1:ℕ):ℝ)*(log n - log (6*(max 1 (μ d-1):ℕ))) - μ d*log d ≤
      total L d μ / d.totient) : Target L n d μ H lo slope := by
  have pt := Nat.totient_pos.mpr pos
  have e : (μ d:ℝ) = ((μ d-1:ℕ):ℝ)+1 := by exact_mod_cast (show μ d = μ d-1+1 by omega)
  refine ⟨h,?_,?_⟩
  · rw [v,←mul_assoc,mul_right_comm, e]
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    linarith only [mul_le_mul_of_nonneg_right step (Nat.cast_nonneg (μ d-1) (α:=ℝ))]
  rw [←le_div_iff₀ (by positivity)]
  rw [e] at h
  linarith only [h,floor,mul_le_mul_of_nonneg_left rise (Nat.cast_nonneg (μ d-1) (α:=ℝ))]

end Neighbor

end
end Shortest.Frequency
