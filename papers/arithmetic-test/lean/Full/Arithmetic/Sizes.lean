import Arithmetic.Width
import Arithmetic.Lift

/-! Uniform polynomial sizes. Word degree and reversal grade are not
included in these bounds. -/
namespace Arithmetic
open Finset Filter Polynomial
noncomputable section

variable {m n k d D : ℕ} {a c : ℝ} {r : Bool} {s : Finset ℕ} {G : ℤ[X]}

theorem poly_le_block (d : ℕ) : ∀ᶠ m : ℕ in atTop, m^d ≤ block m := by
  filter_upwards [poly_le_block_pow d (by norm_num : (0:ℝ) < 1)] with m h
  rw [Real.rpow_one] at h
  exact_mod_cast h

theorem poly_lt_block (d : ℕ) : ∀ᶠ m : ℕ in atTop, m^d < block m := by
  filter_upwards [poly_le_block (d+1),eventually_ge_atTop 2] with m h hm
  exact lt_of_lt_of_le (Nat.pow_lt_pow_right (by omega) (by omega : d < d+1)) h

theorem cap_size (hm : 2 ≤ m) : cap m ≤ m^3 := by
  exact (cap_upper hm).trans ((Nat.mul_le_mul_right (m^2) hm).trans (by ring_nf; exact le_rfl))

theorem mem_extra (hm : 2 ≤ m) :
    d ∈ extra m k ↔ IsPrimePow d ∧ width m / 4 ≤ score k d :=
  mem_powers (by have := width_pos hm; unfold width at this; positivity)

theorem retained_sub_extra (hm : 2 ≤ m) (ha : eps m ≤ a) : retained m k a ⊆ extra m k := by
  intro i hi
  obtain ⟨hp,hs⟩ := (mem_retained (by omega) ((eps_pos hm).trans_le ha)).mp hi
  exact (mem_extra hm).mpr ⟨hp,le_trans
    (div_le_self (width_pos hm).le (by norm_num : (1:ℝ) ≤ 4))
    ((mul_le_mul_of_nonneg_right ha (scale_pos (by omega)).le).trans hs)⟩

theorem extra_le (hm : 64 ≤ m) (hw : 4 ≤ width m)
    (hk : k ≤ cap m) (hd : d ∈ extra m k) : d ≤ m^5 := by
  obtain ⟨hp,hs⟩ := (mem_extra (by omega)).mp hd
  have he := power_bound (by linarith : 0 < width m/4) hp hs
  have hb : (4 * (k:ℝ) / (width m/4)) ≤ 4 * (2*(m:ℝ)^2) := by
    refine (div_le_self (by positivity) (by linarith)).trans ?_
    have h : (k:ℝ) ≤ 2*(m:ℝ)^2 := by exact_mod_cast hk.trans (cap_upper (by omega))
    gcongr
  have e : (d:ℝ) ≤ (m:ℝ)^5 := by
    refine he.trans (le_trans (pow_le_pow_left₀ (by have := width_pos (by omega : 2 ≤ m); positivity) hb 2) ?_)
    have hm' : (64:ℝ) ≤ m := by exact_mod_cast hm
    nlinarith [mul_le_mul_of_nonneg_right hm' (by positivity : 0 ≤ (m:ℝ)^4)]
  exact_mod_cast e

theorem size_sub (hm : 64 ≤ m) (hw : 4 ≤ width m) (hk : k ≤ cap m)
    (hs : s ⊆ extra m k) : s ⊆ Icc 1 (m^5) := by
  intro i hi
  exact mem_Icc.mpr ⟨(powers_primePow (hs hi)).pos,extra_le hm hw hk (hs hi)⟩

theorem list_size (hs : s ⊆ Icc 1 D) (f : ℕ → ℕ) (hf : ∀ i ∈ s, f i ≤ k) :
    (∏ i ∈ s, cyclotomic i ℤ ^ f i).natDegree ≤ D * (k * D) := by
  have hcard : s.card ≤ D := by simpa [Nat.card_Icc] using card_le_card hs
  refine (natDegree_prod_le _ _).trans ?_
  refine (sum_le_card_nsmul _ _ (k*D) ?_).trans ?_
  · intro i hi
    rw [natDegree_pow,natDegree_cyclotomic]
    exact Nat.mul_le_mul (hf i hi) ((Nat.totient_le i).trans (mem_Icc.mp (hs hi)).2)
  · simpa only [smul_eq_mul] using Nat.mul_le_mul_right (k*D) hcard

theorem listPoly_size (hs : s ⊆ Icc 1 D) : (listPoly s).natDegree ≤ D^2 := by
  simpa only [listPoly,pow_one,one_mul,sq] using
    list_size (k := 1) hs (fun _ => 1) (fun _ _ => le_rfl)

theorem order_size (hm : 64 ≤ m) (hw : 4 ≤ width m) (hk : k ≤ cap m)
    (hb : k ≤ 2 * block m) :
    (orderPoly m k).natDegree ≤ m^3 + m^13 := by
  rw [orderPoly_retained (by omega) hb zero_lt_one le_rfl]
  refine natDegree_mul_le.trans (Nat.add_le_add ?_ ?_)
  · have hx : (X-1 : ℤ[X]).natDegree = 1 := by simpa using natDegree_X_sub_C (1:ℤ)
    rw [natDegree_pow,hx,mul_one]
    exact hk.trans (cap_size (by omega))
  · have hs : retained m k 1 ⊆ extra m k :=
      retained_sub_extra (by omega) ((eps_le (by omega)).trans (by norm_num))
    have h := list_size (size_sub hm hw hk hs) (mult m k) fun i _ =>
      (mult_le m k i).trans (hk.trans (cap_size (by omega)))
    exact h.trans (by ring_nf; exact le_rfl)

theorem total_size (hm : 64 ≤ m) (hw : 4 ≤ width m) (hk : k ≤ cap m)
    (hb : k ≤ 2 * block m) (hs : s ⊆ extra m k) :
    (orderPoly m k).natDegree + (listPoly s).natDegree + 1 ≤ m^14 := by
  have h0 := order_size hm hw hk hb
  have h1 := listPoly_size (size_sub hm hw hk hs)
  rw [← pow_mul,show 5 * 2 = 10 by decide] at h1
  have h2 := Nat.pow_le_pow_right (show 0 < m by omega) (by decide : 3 ≤ 13)
  have h3 := Nat.pow_le_pow_right (show 0 < m by omega) (by decide : 10 ≤ 13)
  have h4 : 4 * m^13 ≤ m^14 := by
    rw [show m^14 = m*m^13 by ring]
    exact Nat.mul_le_mul_right _ (by omega)
  have : 0 < m^13 := pow_pos (by omega) _
  omega

/-- All polynomial size constraints used by the basic lift. -/
def Room (m : ℕ) : Prop :=
  64 ≤ m ∧ 4 ≤ width m ∧ m^14 ≤ block m

theorem room_eventually : ∀ᶠ m : ℕ in atTop, Room m :=
  (eventually_ge_atTop 64).and ((width_atTop.eventually (eventually_ge_atTop 4)).and
    (poly_le_block 14))

theorem Room.order_le (h : Room m) (hk : k ≤ cap m) : k ≤ block m :=
  (hk.trans (cap_size (by have := h.1; omega))).trans
    ((Nat.pow_le_pow_right (by have := h.1; omega) (by decide : 3 ≤ 14)).trans h.2.2)

theorem Room.grade (h : Room m) (hn : InBlock m n) (hk : k ≤ cap m)
    (hs : s ⊆ extra m k) :
    (orderPoly m k).natDegree + (listPoly s).natDegree ≤ n-1 := by
  have hh := total_size h.1 h.2.1 hk ((h.order_le hk).trans (by omega)) hs
  have := h.2.2.trans hn.1
  omega

theorem Success.odd_lift (hm : Room m) (hn : InBlock m n) (ha : Allowed m a)
    (h : Success m n k r a c G) :
    ∃ H, Lift n k r (orderPoly m k) (listPoly (retained m k a)) G H := by
  have he := hm.1
  have hk : k ≤ 2 * block m := (hm.order_le h.2.1).trans (by omega)
  exact h.2.2.1.lift hn.pos (order_monic (by omega) hk) (reverse_order (by omega) hk)
    (fun _ hi => powers_primePow hi) (hm.grade hn h.2.1 (retained_sub_extra (by omega) ha.1))

end
end Arithmetic
