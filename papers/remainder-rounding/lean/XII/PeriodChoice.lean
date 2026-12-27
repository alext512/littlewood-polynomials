import XII.EdgePrice

/-! The selected time divides n, has multiplicity one, and cannot divide s. -/
namespace XII
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

variable {P Q n k d L r Z z t : ℕ} {a A ε γ : ℝ}

theorem Family.odd_right (h : Family P Q) : Q.minFac ≠ 2 := by
  have hh := h.odd
  rw [Nat.odd_iff] at hh
  omega

theorem Family.not_two (h : Family P Q) : ¬2 ∣ Q := by
  intro hd
  exact h.odd_right ((pp_base Nat.prime_two.isPrimePow h.right hd).symm.trans Nat.prime_two.minFac_eq)

theorem Family.no_time (h : Family P Q) (he : Edge P n k Z) : ¬ reservedTime P Z ∣ P*Q := by
  unfold reservedTime
  split_ifs with hp
  · have hh : 2*P ∣ Z := by
      have hu := mul_dvd_mul_left 2 (he.half hp)
      rwa [Nat.mul_div_cancel' he.dyad.even] at hu
    intro ht
    apply h.not_two
    apply Nat.dvd_of_mul_dvd_mul_left h.left.pos
    rw [mul_comm P 2]
    exact hh.trans ht
  intro ht
  exact h.not_two (he.dyad.even.trans (Nat.dvd_of_mul_dvd_mul_left h.left.pos ht))

theorem Family.coprime_time (h : Family P Q) (he : Edge P n k Z) :
    Q.Coprime (reservedTime P Z) := by
  have hz : Pair Q Z := ⟨h.right,he.dyad.pp,by rw [he.dyad.base]; exact h.odd_right⟩
  rw [reservedTime]
  split
  · exact hz.coprime
  exact h.coprime.symm.mul_right hz.coprime

structure Companion (P Q r n k L t : ℕ) : Prop extends Balanced P Q r n k L where
  choice : ∃ Z, Edge P n k Z ∧ t = reservedTime P Z

theorem Companion.pos_t (h : Companion P Q r n k L t) : 0 < t := by
  obtain ⟨Z,hz,rfl⟩ := h.choice
  exact hz.pos h.left

theorem Companion.simple (h : Companion P Q r n k L t) : copies n k t = 1 := by
  obtain ⟨Z,hz,rfl⟩ := h.choice
  exact hz.simple h.left h.toRange

theorem Companion.idx (h : Companion P Q r n k L t) : t ∈ Icc 1 (4*k) :=
  h.active_index h.pos_t (by rw [h.simple]; decide)

theorem Companion.reserved (h : Companion P Q r n k L t) : initialOrder P Q L t := by
  obtain ⟨Z,hz,rfl⟩ := h.choice
  exact hz.reserve_order h.left h.toThin

theorem Companion.period (h : Companion P Q r n k L t) : t ∣ n :=
  h.grid.dvd h.idx h.reserved

theorem Companion.off (h : Companion P Q r n k L t) : ¬ t ∣ P*Q := by
  obtain ⟨Z,hz,rfl⟩ := h.choice
  exact h.toFamily.no_time hz

theorem Companion.ne_s (h : Companion P Q r n k L t) : t ≠ P*Q :=
  fun e => h.off (dvd_of_eq e)

theorem Companion.ne_Q (h : Companion P Q r n k L t) : t ≠ Q :=
  fun e => h.off (e ▸ dvd_mul_left _ _)

theorem Companion.ne_one (h : Companion P Q r n k L t) : t ≠ 1 :=
  fun e => h.off (e ▸ one_dvd _)

theorem Companion.pure (h : Companion P Q r n k L t) (hp : P.minFac = 2) :
    IsPrimePow t := by
  obtain ⟨Z,hz,rfl⟩ := h.choice
  rw [reservedTime,if_pos hp]
  exact hz.dyad.pp

theorem Companion.t_price (h : Companion P Q r n k L t) (ha : Cheb A) :
    Real.log (payment n k t) ≤ (40+16*A)*level k := by
  obtain ⟨Z,hz,rfl⟩ := h.choice
  exact hz.pay h.left h.toRange ha

theorem Family.companion (h : Family P Q) :
    ∀ᶠ r : ℕ in atTop, ∃ t, Companion P Q r (sites P Q r) (demand Q r) (horizon r) t := by
  filter_upwards [h.balanced,h.has_edge] with r hb he
  obtain ⟨Z,hz,_⟩ := he
  exact ⟨_,hb,Z,hz,rfl⟩

end
end XII
