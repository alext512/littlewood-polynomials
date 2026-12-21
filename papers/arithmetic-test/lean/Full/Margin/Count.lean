import Margin.Progression

noncomputable section

open Finset

namespace Margin

variable {X L W : ℕ} {T : ℝ} {outer inner : ℕ → Prop} {s : Finset ℕ}

theorem Rules.period_bound (h : Rules X L W T outer inner) (hs : Unresolved X outer inner s) :
    (L : ℝ) * (s.card : ℝ) ≤ 2 * ((W : ℝ) + T) := by
  have hn : L * s.card ≤ 2 * (W * jump W T) :=
    (Nat.mul_le_mul_left L (h.count hs)).trans h.mod_mul.le
  have he : (L : ℝ) * (s.card : ℝ) ≤ 2 * ((W : ℝ) * (jump W T : ℝ)) :=
    by exact_mod_cast hn
  linarith only [he, (jump_bounds h.period h.threshold).2]

theorem Rules.divisor_bound (h : Rules X L W T outer inner) (hs : Unresolved X outer inner s) :
    L * s.card ≤ 2*X := by
  have inj : Set.InjOn (fun n => n / L) (s : Set ℕ) := by
    intro i hi j hj he
    have e := congrArg (fun t => L * t) he
    exact (h.recover hs hi).symm.trans (e.trans (h.recover hs hj))
  have mem : ∀ n ∈ s, n/L ∈ Icc 1 (2*X/L) := by
    intro n hn
    obtain ⟨hl, hh, ho, _⟩ := hs n hn
    have hdiv := h.necessary n hl hh ho
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (h.positive.trans_le hl) hdiv) h.divisor,
      Nat.div_le_div_right hh.le⟩
  have hc := card_le_card_of_injOn (fun n => n/L) mem inj
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
  exact (Nat.mul_le_mul_left L hc).trans (Nat.mul_div_le _ _)

/-- Equation (40) with a real threshold T, retaining the divisibility-only alternative. -/
theorem eq40 (h : Rules X L W T outer inner) (hs : Unresolved X outer inner s) :
    (s.card : ℝ) ≤ min (2 * ((W : ℝ) + T) / (L : ℝ)) (2 * (X : ℝ) / (L : ℝ)) := by
  have hp : (0 : ℝ) < L := by exact_mod_cast h.divisor
  exact le_min ((le_div_iff₀' hp).mpr (h.period_bound hs))
    ((le_div_iff₀' hp).mpr (by exact_mod_cast h.divisor_bound hs))

end Margin
