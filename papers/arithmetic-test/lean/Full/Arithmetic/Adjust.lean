import Arithmetic.Space

/-! Add one evaluation at a time, matching the current real target.
The integral changes retain divisibility by four before symmetrization. -/
namespace Arithmetic
open Finset Polynomial
noncomputable section

def Aligned (m n k : ℕ) (s : Finset ℕ) (H : ℤ[X]) (W : ℝ[X]) : Prop :=
  H.natDegree < n ∧ W.natDegree < n ∧ (pad m k s).map toReal ∣ W - H.map toReal

variable {m n k d : ℕ} {a : ℝ} {s : Finset ℕ} {H H₀ : ℤ[X]} {W W₀ : ℝ[X]}

theorem adjust_degree (hm : Space m) (hn : InBlock m n) (hk : k ≤ cap m)
    (ht : s ⊆ extra m k) (hd : d ∈ extra m k) (hne : d ∉ s)
    {R : ℤ[X]} (hr : R.natDegree < d.totient) :
    (4 * pad m k s * R).natDegree < n := by
  have he := pad_degree hm.room hk (insert_subset hd ht)
  rw [pad_insert hne,natDegree_mul (pad_monic hm.room hk s).ne_zero
    (cyclotomic.monic d ℤ).ne_zero,natDegree_cyclotomic] at he
  have := hm.room.2.2.trans hn.1
  refine natDegree_mul_le.trans_lt ?_
  have hu : (4 * pad m k s).natDegree ≤ (pad m k s).natDegree := by
    refine natDegree_mul_le.trans ?_
    rw [natDegree_ofNat,zero_add]
  omega

theorem Aligned.step (hm : Space m) (hn : InBlock m n) (hk : k ≤ cap m) (ha : Allowed m a)
    (hs : retained m k a ⊆ s) (ht : s ⊆ extra m k) (hd : d ∈ extra m k) (hne : d ∉ s)
    (h : Aligned m n k s H W) :
    ∃ H' W', Aligned m n k (insert d s) H' W' ∧ 4 * pad m k s ∣ H' - H ∧
      ∀ j, |W'.coeff j - W.coeff j| ≤ delta m a / (4 * (m:ℝ)^5) := by
  have h0 := (powers_primePow hd).pos
  have hc := scalar_mem hm.room hk ha hs ht hd hne
  have hp := scalar_pos m k d s
  obtain ⟨R,hr,hE⟩ := round_step h0 hc hp (W - H.map toReal)
  have he : ∀ z, IsPrimitiveRoot z d →
      ((pad m k s).map toReal).map rC ∣ packet z d (m^5) (k+1) := by
    rw [rC_toReal]
    exact fun _ hz => packet_for_pad hm.room hk ha hs ht hd hne hz
  obtain ⟨Y,hy,hb,hy0,hyc⟩ := interpolate_real h0 (extra_le hm.room.1 hm.room.2.1 hk hd)
    (hm.window hn) (Nat.succ_pos k) (by positivity) hE he
  refine ⟨H + 4 * pad m k s * R,W+Y,⟨?_,?_,?_⟩,?_,?_⟩
  · exact (natDegree_add_le _ _).trans_lt (max_lt h.1 (adjust_degree hm hn hk ht hd hne hr))
  · rw [Nat.succ_eq_add_one] at hy
    have := hm.operator hn hk
    have := hn.pos
    exact (natDegree_add_le _ _).trans_lt (max_lt h.2.1 (by omega))
  · rw [pad_insert hne,Polynomial.map_mul,map_cyclotomic,Polynomial.map_add]
    have hrel := hc.real_coprime hp
    rw [map_cyclotomic] at hrel
    apply hrel.symm.mul_dvd
    · have hdiv : pad m k s ∣ 4 * pad m k s * R :=
        dvd_mul_of_dvd_left (dvd_mul_left _ _) _
      rw [add_sub_add_comm]
      exact dvd_add h.2.2 (dvd_sub hy0 (Polynomial.map_dvd _ hdiv))
    · convert hyc using 1
      ring
  · rw [add_sub_cancel_left]
    exact dvd_mul_right _ _
  · intro j
    rw [coeff_add,add_sub_cancel_left]
    exact (hb j).trans (hm.step_cost hn hk ha ht hd (fun h => hne (hs h)))

theorem Aligned.fill_aux (hm : Space m) (hn : InBlock m n) (hk : k ≤ cap m)
    (ha : Allowed m a) (h : Aligned m n k (retained m k a) H₀ W₀)
    (t : Finset ℕ) (ht : t ⊆ extra m k \ retained m k a) :
    ∃ H W, Aligned m n k (t ∪ retained m k a) H W ∧
      4 * pad m k (retained m k a) ∣ H-H₀ ∧
      ∀ j, |W.coeff j - W₀.coeff j| ≤ t.card * (delta m a / (4 * (m:ℝ)^5)) := by
  induction t using Finset.induction_on with
  | empty => exact ⟨H₀,W₀,by simpa using h,by simp,fun _ => by simp⟩
  | @insert d t hne ih =>
    have ht' := (subset_insert d t).trans ht
    obtain ⟨he,hne'⟩ := mem_sdiff.mp (ht (mem_insert_self _ _))
    obtain ⟨H,W,hg,hH,hW⟩ := ih ht'
    have hs : retained m k a ⊆ t ∪ retained m k a := subset_union_right
    have hv : t ∪ retained m k a ⊆ extra m k :=
      union_subset (ht'.trans sdiff_subset) (retained_sub_extra hm.ge ha.1)
    obtain ⟨H',W',hg',hH',hW'⟩ := hg.step hm hn hk ha hs hv he (by simp [hne,hne'])
    refine ⟨H',W',by rwa [insert_union],?_,?_⟩
    · have hdiv := (mul_dvd_mul_left 4 (pad_dvd m k hs)).trans hH'
      simpa only [sub_add_sub_cancel] using dvd_add hdiv hH
    · intro i
      rw [card_insert_of_not_mem hne,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
      exact (abs_sub_le _ (W.coeff i) _).trans (add_le_add (hW' i) (hW i))

theorem Aligned.fill (hm : Space m) (hn : InBlock m n) (hk : k ≤ cap m)
    (ha : Allowed m a) (h : Aligned m n k (retained m k a) H₀ W₀) :
    ∃ H W, Aligned m n k (extra m k) H W ∧
      4 * pad m k (retained m k a) ∣ H-H₀ ∧
      ∀ j, |W.coeff j - W₀.coeff j| ≤ delta m a / 4 := by
  obtain ⟨H,W,hg,hH,hW⟩ := h.fill_aux hm hn hk ha _ (Finset.Subset.refl _)
  rw [sdiff_union_of_subset (retained_sub_extra hm.ge ha.1)] at hg
  refine ⟨H,W,hg,hH,fun i => (hW i).trans ?_⟩
  have hc := card_le_card (size_sub hm.room.1 hm.room.2.1 hk (show extra m k \ retained m k a ⊆ extra m k from sdiff_subset))
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hc
  have hd := delta_pos m a
  have he : (0:ℝ) < m := by exact_mod_cast (show 0 < m by have := hm.ge; omega)
  calc _
      ≤ (m:ℝ)^5 * (delta m a / (4 * (m:ℝ)^5)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
    _ = _ := by field_simp; ring

end
end Arithmetic
