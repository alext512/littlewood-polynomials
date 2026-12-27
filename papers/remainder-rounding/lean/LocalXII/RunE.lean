import LocalXII.Programs
import LocalXII.Progression

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Spec
open SignReserve Schedule Compression
variable {n k d D q w : ℕ} {mode : Option ℤ} {L G T₀ : ℤ[X]}
  {A δ : ℝ} {x y : Data}

open Filter
variable {a b : ℕ} {ε : ℝ}

theorem progression_plan (ha : 0 < a) (hb : 0 < b) (even : 2 ∣ b) (pe : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, ∀ k : ℕ, 0 < k → (k:ℝ) ≤ endpoint a b j →
      k < T (a*b^j) ∧ logB (a*b^j) k = k*rho a b ∧
      (2*k:ℝ)^4716 * B (a*b^j) k ≤ (a*b^j:ℕ) ∧
      vanCost k ≤ ε * along a b j ∧ Real.exp (1600*vanCost k) ≤ (a*b^j:ℕ) ∧
      ∀ mode, RightSign mode k → Executable (a*b^j) k mode (alternating (leastRank k)) := by
  filter_upwards [progression ha hb even pe] with j h k hk le
  obtain ⟨pick,he,long,l,pay,_⟩ := h k hk le
  exact ⟨pick,he,long,l,pay,fun _ sg => uniform_plan hk pick sg long pay⟩

end Spec

end
end LocalXII
