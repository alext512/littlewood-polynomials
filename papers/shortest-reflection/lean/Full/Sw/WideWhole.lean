import Sw.WideSpan
import Sw.CashModes
import Sw.HalfPrice

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Wide
open Real Symmetry

variable {n k r d j m q Q : ℕ} {u c : Seq ℝ} {g : Seq ℤ} {bad : Finset ℕ}
    {x y z : ℝ}

set_option exponentiation.threshold 6000000

variable {w : Seq ℝ} {Y : ℤ[X]} {u' v' : Biased.Bias n} {g' : Fin n → ℤ}
    {σ : ℤ} {V : Biased.Table n d} {a : Biased.Mode d Q}

open Criteria Criteria.Coins
variable {Y' : Fin n → ℤ} {W : Biased.Bias (m+m)}
  {A : Biased.Table (m+m) d} {Z : Fin (m+m) → ℤ}

theorem modulus_pos (p : 2 ≤ n) : 0 < modulus n := by
  have t (e : ℕ) : 0 < n^e := pow_pos (by omega) _
  exact t _

theorem charge_full (s : Interior n w bad) (V : Biased.Table n d) (co : Columns k 923521 V)
    (lo : 725000 ≤ k) (hi : k ≤ 1028812880431) (pn : 2^5703028 ≤ n)
    (a : Biased.Mode d (modulus n))
    (h : variation (traceAt w n) (angles V a) ≤ cost n k) :
    (∀ i, |angles V a i| ≤ √(limit n)) ∧ InList k (angles V a) ∧
    (∀ Y, Aligned frame31 k n w Y →
      ∑ i, angles V a i * (traceAt w n i - (valuesOf Y n i:ℝ)) = 0) := by
  have p := modulus_pos (enough pn)
  rw [←half_angle _ a p] at h ⊢
  apply span (u':=frac V (halfAngle a p)) lo hi pn s (co.wave (halfAngle a p))
    (g':=rowRound V _ (halfAngle a p)) (fun _ => rfl) (frac_near V _)
  rw [conversion]
  linarith only [h,(charge hi (enough pn)).1]

theorem charge_folded (s : Interior (m+m) w bad) (V : Biased.Table (m+m) d)
    (co : Columns k 923521 (totalV σ V)) (sg : σ=1 ∨ σ= -1)
    (lo : 725000 ≤ k) (hi : k ≤ 1028812880431) (pn : 2^5703028 ≤ m+m)
    (a : Biased.Mode d (modulus (m+m)))
    (h : variation (avg σ (traceAt w (m+m))) (angles (halfV σ V) a) ≤ cost (m+m) k) :
    let u := doubled (σ:ℝ) (angles (halfV σ V) a)
    (∀ i, |u i| ≤ √(limit (m+m))) ∧ InList k u ∧
    (∀ Y, Aligned frame31 k (m+m) w Y →
      ∑ i, u i * (traceAt w (m+m) i - (valuesOf Y (m+m) i:ℝ)) = 0) := by
  have p := modulus_pos (enough pn)
  rw [←half_angle _ a p] at h ⊢
  apply span lo hi pn s (co.wave (halfAngle a p)) (doubled_frac sg V _)
    (doubled_near sg (frac_near (halfV σ V) _))
  apply (avg_energy sg _ _).trans
  rw [conversion]
  linarith only [h]

end Wide

end
end Shortest.Frequency
