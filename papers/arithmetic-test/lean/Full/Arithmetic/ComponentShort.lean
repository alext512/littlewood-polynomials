import Arithmetic.BaseComponent
import Arithmetic.ShortClosure

/-! The shorter list also has full components at each base. -/
namespace Arithmetic.Component
open Finset Polynomial
noncomputable section

variable {m k : ℕ}

theorem Complete.short_list (hm : 2 ≤ m) (hk : 0 < k) (a : ℝ) :
    Complete (short m k a) := by
  exact ⟨fun _ h => powers_primePow (mem_short.mp h).1,
    fun _ hd _ he he' => short_closed hm hk hd he he'⟩

end
end Arithmetic.Component
