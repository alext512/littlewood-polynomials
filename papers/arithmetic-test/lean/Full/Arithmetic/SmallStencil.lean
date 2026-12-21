import Arithmetic.Suborder
import Arithmetic.Stencil

/-! The auxiliary degree ceiling in §7. Here the modulus used in the
collision counts all monomial remainders. Its larger range still fits. -/
namespace Arithmetic.Grid
open Finset Polynomial Filter
noncomputable section

def ceiling (m : ℕ) := ⌈scale m ^ 14⌉₊

variable {m k r : ℕ} {a : ℝ}

theorem ceiling_bounds (hm : 32768 ≤ m) : m^13 < ceiling m ∧ ceiling m ≤ m^14 := by
  have hp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  constructor
  · have hb : (2:ℝ)^14 < m := by exact_mod_cast (show 2^14 < m by norm_num; omega)
    have h : (m:ℝ)^13 < ((m:ℝ)/2)^14 := by
      rw [div_pow,lt_div_iff₀ (by norm_num),pow_succ (m:ℝ) 13]
      exact mul_lt_mul_of_pos_left hb (by positivity)
    have he := h.trans_le ((pow_le_pow_left₀ (by positivity) (scale_half m) 14).trans
      (Nat.le_ceil _))
    exact_mod_cast he
  · apply Nat.ceil_le.mpr
    rw [Nat.cast_pow]
    exact pow_le_pow_left₀ (by linarith [scale_half m]) (scale_le m) _

theorem collision_size (hm : 32768 ≤ m) (hr : r ≤ 42*m^5) :
    Fourier.modulus (ceiling m) r ^ r < 2 ^ ceiling m := by
  obtain ⟨hl,hu⟩ := ceiling_bounds hm
  have hp : 0 < m := by omega
  have he : 1 + 2 * ceiling m ≤ (2^m)^15 := by
    calc
      _ ≤ 3*m^14 := by have := pow_pos hp 14; omega
      _ ≤ m*m^14 := Nat.mul_le_mul_right _ (by omega)
      _ = m^15 := by ring
      _ ≤ _ := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
  have hx : 15 * ((r+1)*r) ≤ m^11 := by
    have hh : r+1 ≤ 43*m^5 := by have := pow_pos hp 5; omega
    calc
      _ ≤ 15 * ((43*m^5)*(42*m^5)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hh hr)
      _ = 27090 * m^10 := by ring
      _ ≤ m * m^10 := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  unfold Fourier.modulus
  rw [← pow_mul]
  refine (Nat.pow_le_pow_left he ((r+1)*r)).trans_lt ?_
  rw [← pow_mul,← pow_mul]
  apply Nat.pow_lt_pow_right (by decide)
  refine (Nat.mul_le_mul_left m hx).trans_lt ?_
  rw [show m*m^11=m^12 by ring]
  exact (Nat.pow_le_pow_right hp (by decide : 12 ≤ 13)).trans_lt hl

theorem find_short (hm : Regular m) (hm' : 32768 ≤ m)
    (hs : Roster m k (retained m k a)) (ha : Allowed m a) :
    ∃ A, Tiny (basePoly m k a) A (ceiling m) ∧ ∀ i, |A.coeff i| ≤ 1 := by
  have hd : (basePoly m k a).natDegree ≤ 42*m^5 := by
    rw [basePoly,table_dimension hs]
    have h := (rows_fifth hm hs.bound hs.sub).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [hm.scale_large])
        (scale_le m) 5) (by norm_num))
    exact_mod_cast h
  have hk := (hm.room.order_le hs.bound).trans (show block m ≤ 2*block m by omega)
  have hg : 0 < m := by omega
  have h1 : (basePoly m k a).Monic := table_monic (order_monic hg hk) (list_monic _)
  have h2 : UnitRoots ((basePoly m k a).map toC) :=
    table_unit hg hk (fun i hi => (hs.primePow hi).pos)
  have h3 := (stencil_coprime m k).of_isCoprime_of_dvd_left
    (stencil_contains hm.room hs.bound ha)
  obtain ⟨Q,hq,hw,hb,hc⟩ := collision h1 h2 (collision_size hm' hd)
  obtain ⟨A,hA,hD,hsa,h0,ht⟩ := trim h3 hq hw hb hc
  refine ⟨A,⟨hA,h0,hD,tiny_budget hD ht,?_⟩,ht⟩
  exact fun b => (stretch hs ha b).trans (_root_.map_dvd _ hsa)

theorem short_annihilator :
    ∀ᶠ m : ℕ in atTop, ∀ k, 0 < k → k ≤ cap m → ∀ a, Allowed m a →
      ∃ A, Tiny (basePoly m k a) A ⌈scale m ^ 14⌉₊ ∧ ∀ i, |A.coeff i| ≤ 1 := by
  filter_upwards [regular_eventually,eventually_ge_atTop 32768] with m hm hm'
  intro k hk0 hk a ha
  exact find_short hm hm' (ordinary_roster hm.room hk0 hk ha.1 (ha.2.trans (by norm_num))) ha

end
end Arithmetic.Grid
