import Arithmetic.Enumeration
import Arithmetic.Period

/-! The degree qualification in §17. Even on passing inputs, the grade
and the actual binary quotient grow like n, as does each sign word. -/
namespace Arithmetic
open Filter Finset Polynomial
noncomputable section

variable {m n k : ℕ} {a c : ℝ} {r : Bool} {P V G : ℤ[X]}

theorem Parity.quotient_degree (hn : 0 < n) (hp : P.Monic) (h : Parity n P V G) :
    (ones F₂ n /ₘ P.map modTwo).natDegree = n-1-P.natDegree := by
  obtain ⟨Q,hq⟩ := h.dvd
  obtain ⟨hz,he⟩ := ones_exact F₂ hn
  rw [hq] at hz he ⊢
  rw [mul_divByMonic_cancel_left _ (hp.map modTwo)]
  rw [natDegree_mul (hp.map modTwo).ne_zero (right_ne_zero_of_mul hz),hp.natDegree_map] at he
  omega

theorem long_grades :
    ∀ᶠ m : ℕ in atTop, ∀ n k r a c G, InBlock m n → Success m n k r a c G →
      let P := orderPoly m k
      let l := n-1-P.natDegree
      (ones F₂ n /ₘ P.map modTwo).natDegree = l ∧
        m*(n-l) ≤ n ∧ ∀ f : Bits n, (Obstruction.polynomial n (signs f)).natDegree = n-1 := by
  filter_upwards [room_eventually,poly_le_block 15] with m hm ht
  intro n k r a c G hn h
  have he := hm.1
  have hk : k ≤ 2*block m := (hm.order_le h.2.1).trans (by omega)
  have hp := order_monic (by omega : 0 < m) hk
  refine ⟨h.2.2.1.1.quotient_degree hn.pos hp,?_,fun f => (signs_degree hn.pos (signs_signs f)).2⟩
  have hd := total_size hm.1 hm.2.1 h.2.1 hk (Subset.refl (extra m k))
  exact (Nat.mul_le_mul_left m (by omega : n-(n-1-(orderPoly m k).natDegree) ≤ m^14)).trans
    ((show m*m^14 = m^15 by ring).le.trans (ht.trans hn.1))

theorem first_order (b : ℕ) (r : Bool) : AtLeast (b+b) 1 r := by
  let f : Bits (b+b) := fun j => decide (j.val < b)
  have hf (i : ℕ) (hi : i < b+b) : signs f i = if i < b then 1 else -1 := by
    simp [f,signs,hi]
  refine ⟨f,?_,?_⟩
  · intro j hj
    have hz : j = 0 := by omega
    rw [hz,Obstruction.moment,sum_range_add]
    have h1 (i) (hi : i ∈ range b) : signs f i * (i:ℤ)^0 = 1 := by
      have := mem_range.mp hi
      rw [hf _ (by omega),if_pos this,pow_zero,mul_one]
    have h2 (i) (hi : i ∈ range b) : signs f (b+i) * ((b+i:ℕ):ℤ)^0 = -1 := by
      have := mem_range.mp hi
      rw [hf _ (by omega),if_neg (by omega),pow_zero,mul_one]
    rw [sum_congr rfl h1,sum_congr rfl h2]
    simp
  · intro _ j hj
    rw [hf _ (by omega),hf _ hj,pow_one]
    split_ifs <;> norm_num <;> omega

theorem first_pass (hm : 2 ≤ m) (r : Bool) (a : ℝ) :
    Box m (block m) 1 r a 1 := by
  have hk : 1 ≤ cap m := by
    by_contra! h
    have h0 : cap m = 0 := by omega
    have hh := (cap_le_iff hm 0).mp h0.le
    rw [zero_mul] at hh
    have hm' : 0 < m := by omega
    have : 0 < 2*m^2 := by positivity
    omega
  have hn : InBlock m (block m) := ⟨le_rfl,by have := block_pos m; omega⟩
  apply finite_necessity (by omega) hn (by decide) hk _ a
  obtain ⟨t,rfl⟩ : ∃ t, m = t+1 := ⟨m-1,by omega⟩
  rw [block_succ,two_mul]
  exact first_order _ _

theorem large_quotients :
    ∀ᶠ m : ℕ in atTop, ∀ r : Bool, ∃ (f : Bits (block m)) (G : ℤ[X]),
      let n := block m
      let P := orderPoly m 1
      let l := n-1-P.natDegree
      Success m n 1 r (eps m) 1 G ∧ Obstruction.Order n (signs f) 1 ∧ Meets r n 1 (signs f) ∧
        (Obstruction.polynomial n (signs f)).natDegree = n-1 ∧
        (ones F₂ n /ₘ P.map modTwo).natDegree = l ∧ m*(n-l) ≤ n := by
  filter_upwards [eventually_ge_atTop 2,long_grades] with m hm h
  intro r
  have hn : InBlock m (block m) := ⟨le_rfl,by have := block_pos m; omega⟩
  obtain ⟨G,hG⟩ := first_pass hm r (eps m)
  obtain ⟨he,hb,hf⟩ := h _ _ _ _ _ _ hn hG
  have ha : AtLeast (block m) 1 r := by
    obtain ⟨t,rfl⟩ : ∃ t, m = t+1 := ⟨m-1,by omega⟩
    rw [block_succ,two_mul]
    exact first_order _ _
  obtain ⟨f,ho,hr⟩ := ha
  exact ⟨f,G,hG,ho,hr,hf f,he,hb⟩

end
end Arithmetic
