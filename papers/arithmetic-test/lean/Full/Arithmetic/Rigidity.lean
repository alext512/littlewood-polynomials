import Arithmetic.FreeDegree
import Arithmetic.Average

/-! The close-mode theorem and hence the analytic input to classwise
sign realization, uniformly in all the requests. -/
namespace Arithmetic
open Finset Filter
noncomputable section

variable {m k d : ℕ} {a : ℝ} {f : ℕ → ℕ}

theorem Constraints.surplus (h : Constraints m k a f) (hd : d ∈ band m)
    (hu : basePad m k a d < f d) : d ∈ extra m k ∧ f d ≤ mult m k d + 1 := by
  have hn : d ≠ 1 := by
    rintro rfl
    simp [basePad,padding,h.first] at hu
  have hr := (Nat.zero_le _).trans_lt hu
  have hp : IsPrimePow d := by
    by_contra hm
    exact hr.ne' (h.no_mixed hd hn hm)
  have he := h.cost_bound hd hp hu
  have hk := (Nat.sub_le (f d) 1).trans (h.pp_order hd hp)
  have hw := width_pos h.deep.ge
  have hx : 1 ≤ cost m (f d-1) := by
    have hh := cost_mono (m := m) (Nat.zero_le (f d-1)) (hk.trans
      ((h.deep.room.order_le h.bound).trans (by omega)))
    simpa [cost] using hh
  have hl : cost m (f d-1) < Real.exp (score k d) := by
    rw [← Real.log_lt_log_iff (cost_pos _ _) (Real.exp_pos _),Real.log_exp]
    linarith
  exact ⟨(mem_extra h.deep.ge).mpr ⟨hp,by linarith [Real.log_nonneg hx]⟩,
    by have := mult_lower hk hl; omega⟩

theorem padding_mono {s t : Finset ℕ} (h : s ⊆ t) (m k d : ℕ) :
    padding m k s d ≤ padding m k t d := by
  by_cases hd : d ∈ s
  · simp [padding,hd,h hd]
  · unfold padding
    split_ifs <;> omega

theorem Deep.rigid (h : Deep m) (hk : 0 < k) (hc : k ≤ cap m) (ha : Allowed m a) :
    Rigid m k a := by
  intro f h1 h2 h3 i hi
  have hf : Constraints m k a f := ⟨h,hk,hc,ha,h1,h2,h3⟩
  rcases le_or_gt (f i) (basePad m k a i) with hle|hgt
  · exact hle.trans (padding_mono (retained_sub_extra h.ge ha.1) _ _ _)
  obtain ⟨he,hb⟩ := hf.surplus hi hgt
  rwa [fullPad,padding,if_neg (powers_primePow he).ne_one,if_pos he]

theorem close_eventually : ∀ᶠ m : ℕ in atTop, CloseAt m := by
  filter_upwards [deep_eventually] with m hm
  exact hm.close fun _ hk hc _ ha => hm.rigid hk hc ha

theorem counts_eventually : ∀ᶠ m : ℕ in atTop, CountsAt m :=
  counts_of_close_prepared close_eventually prepared_eventually

theorem sufficient : ∀ᶠ m : ℕ in atTop, ∀ n k r, InBlock m n →
    ∀ a, Allowed m a → Box m n k r a (1-margin m a) → Exact n k r := by
  filter_upwards [counts_eventually] with m hm
  exact fun _ _ _ hn _ ha => hm.sufficient hn ha

end
end Arithmetic
