import LocalXII.Truncated

namespace LocalXII
open Polynomial Finset Arithmetic
noncomputable section

namespace Spec

variable {k n s j t d p : ℕ}

theorem clear (pp : 0 < p) (den : 0 < d) (hs : IsPrimePow s) :
    (j:ℝ) * (t * Real.log (p:ℝ) / d) < score k s ↔
      p^(j*t*s.totient) < s.minFac^(k*d) := by
  have pf := Nat.minFac_pos s
  have pos := Nat.totient_pos.mpr hs.pos
  have h : p^(j*t*s.totient) < s.minFac^(k*d) ↔
      (p:ℝ)^(j*t*s.totient) < (s.minFac:ℝ)^(k*d) := by
    exact_mod_cast Iff.rfl
  rw [h,← Real.log_lt_log_iff (by positivity : 0 < (p:ℝ)^(j*t*s.totient)) (by positivity),Real.log_pow,Real.log_pow,
    score,← mul_div_assoc,div_lt_div_iff₀ (by positivity) (by positivity)]
  push_cast
  ring_nf

theorem row_choice (hk : 0 < k) (pp : IsPrimePow s) :
    j ≤ b n k s ↔ (j:ℝ)*rate n k < score k s := by
  constructor
  · intro l
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast l) (rate_pos n hk).le).trans_lt
      (b_bound hk pp)
  intro h
  by_contra! hh
  have w : (b n k s:ℝ)+1 ≤ j := by exact_mod_cast hh
  exact (not_le_of_gt h) ((b_next hk pp).trans
    (mul_le_mul_of_nonneg_right w (rate_pos n hk).le))

def accepts (n k s j : ℕ) : Prop :=
  2^(j*rootCost k*s.totient) < s.minFac^k ∧
  2^(j*k*s.totient) < s.minFac^(k*min (r n k) k) ∧
  ∀ t ∈ remaining n k, t.minFac^(j*k*s.totient) < s.minFac^(k*t.totient)

theorem integer_test (hk : 0 < k) (pp : IsPrimePow s) :
    j ≤ b n k s ↔ accepts n k s j := by
  have h := truncated n hk
  have e : (j:ℝ)*rate n k < score k s ↔ ∀ a ∈ rates n k, (j:ℝ)*a < score k s :=
    ⟨fun z a ha => (mul_le_mul_of_nonneg_left (h.2 ha) (by positivity)).trans_lt z,
      fun z => z _ h.1⟩
  have head : (j:ℝ)*floorLog k < score k s ↔ 2^(j*rootCost k*s.totient) < s.minFac^k := by
    simpa only [floorLog,Nat.cast_ofNat,Nat.cast_one,div_one,mul_one] using
      (clear (k:=k) (j:=j) (t:=rootCost k) (show (0:ℕ)<2 by decide)
        (show (0:ℕ)<1 by decide) pp)
  have cut := clear (k:=k) (j:=j) (t:=k) (show (0:ℕ)<2 by decide)
    (lt_min (r_pos n k) hk) pp
  norm_num only [Nat.cast_ofNat] at cut
  have tail (t) (ht : t ∈ remaining n k) :
      (j:ℝ) * score k t < score k s ↔ t.minFac^(j*k*s.totient) < s.minFac^(k*t.totient) :=
    clear (Nat.minFac_pos _) (Nat.totient_pos.mpr (mem_filter.mp ht).2.1.pos) pp
  rw [row_choice hk pp,e]
  constructor
  · intro y
    exact ⟨head.mp (y _ ((mem_rates _).mpr (Or.inl rfl))),
      cut.mp (y _ ((mem_rates _).mpr (Or.inr (Or.inl rfl)))),
      fun t ht => (tail t ht).mp (y _ ((mem_rates _).mpr (Or.inr (Or.inr ⟨t,ht,rfl⟩))))⟩
  rintro ⟨h₁,h₂,h₃⟩ a ha
  rcases (mem_rates a).mp ha with rfl|rfl|⟨t,ht,rfl⟩
  · exact head.mpr h₁
  · exact cut.mpr h₂
  · exact (tail t ht).mpr (h₃ t ht)

end Spec

end
end LocalXII
