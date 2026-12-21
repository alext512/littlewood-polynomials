import Arithmetic.Symmetrize

namespace Arithmetic
open Finset Polynomial Filter
noncomputable section

def average (k l : ℕ) (W : ℝ[X]) :=
  C ((2:ℝ)⁻¹) * (W + turn k l W)

variable {m n k l : ℕ} {a c : ℝ} {D H H₀ P V G T : ℤ[X]} {W : ℝ[X]} {r : Bool}

theorem average_degree (k : ℕ) (hw : W.natDegree ≤ l) : (average k l W).natDegree ≤ l :=
  (natDegree_C_mul_le _ _).trans ((natDegree_add_le _ _).trans (max_le hw (turn_le k hw)))

theorem average_bound (k l : ℕ) (hw : ∀ i, |W.coeff i| ≤ c) (i : ℕ) :
    |(average k l W).coeff i| ≤ c := by
  rw [average,coeff_C_mul,coeff_add,turn_coeff,abs_mul,abs_inv,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have he := abs_add_le (W.coeff i) ((-1:ℝ)^k * W.coeff (revAt l i))
  rw [abs_mul,abs_neg_one_pow,one_mul] at he
  linarith [hw i,hw (revAt l i)]

theorem average_reflects (k n : ℕ) (W : ℝ[X]) :
    Reflects n k (average k (n-1) W).coeff := by
  intro i hi
  rw [average,coeff_C_mul,coeff_C_mul,coeff_add,coeff_add,turn_coeff,turn_coeff,
    revAt_le (by omega),revAt_le (by omega),show n-1-(n-1-i)=i by omega,
    mul_left_comm ((-1:ℝ)^k),mul_add ((-1:ℝ)^k),← mul_assoc ((-1:ℝ)^k),sign_sq,one_mul,add_comm]

theorem average_match (hT : T.Monic) (hr : T.reverse = C ((-1:ℤ)^(k+1)) * T)
    (hH : H.natDegree ≤ l) (hw : W.natDegree ≤ l) (he : 2*D = H + turn k l H)
    (hd : T.map toReal ∣ W - H.map toReal) :
    T.map toReal ∣ average k l W - D.map toReal := by
  have he' := congrArg (Polynomial.map toReal) he
  rw [Polynomial.map_mul,Polynomial.map_ofNat,Polynomial.map_add,turn_map] at he'
  have hb := (natDegree_sub_le W (H.map toReal)).trans (max_le hw (natDegree_map_le.trans hH))
  have hh := turn_dvd (cast_reverse hT hr) hb hd k
  rw [turn_sub] at hh
  have ht := dvd_mul_of_dvd_right (dvd_add hd hh) (C ((2:ℝ)⁻¹))
  rw [← add_sub_add_comm,← he',mul_sub] at ht
  have h2 : C ((2:ℝ)⁻¹) * (2:ℝ[X]) = 1 := by
    rw [← _root_.map_ofNat C 2,← map_mul,inv_mul_cancel₀ (by norm_num),map_one]
  rw [← mul_assoc,h2,one_mul] at ht
  exact ht

theorem Lift.adjust (h : Lift n k r P V G H₀)
    (hb : D.natDegree ≤ n-1) (hd : 2 * (P*V) ∣ D-H₀)
    (hr : r = true → turn k (n-1) D = D) :
    Lift n k r P V G D := by
  refine ⟨hb,?_,?_,hr⟩
  · obtain ⟨A,hA⟩ := hd
    have he := congrArg (Polynomial.map modTwo) hA
    have h2 : (2:(ZMod 2)[X]) = 0 := by
      rw [← _root_.map_ofNat C 2,show (2:ZMod 2) = 0 by decide,map_zero]
    rw [Polynomial.map_sub,h.2.1,Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_ofNat,
      h2,zero_mul,zero_mul,sub_eq_zero] at he
    exact he
  · simpa only [sub_add_sub_cancel] using dvd_add ((dvd_mul_left _ _).trans hd) h.2.2.1

theorem raw_divides (h : Raw m n k a H₀ H W)
    (h₀ : Lift n k r (orderPoly m k) (listPoly (retained m k a)) G H₀) :
    (X-1)^k ∣ H := by
  have he : orderPoly m k ∣ H - H₀ := (dvd_mul_right _ _).trans
    ((dvd_mul_left _ _).trans h.2.2.1)
  have hc : orderPoly m k ∣ H := by simpa using dvd_add he h₀.dvd
  exact (dvd_mul_right _ _).trans hc

theorem Raw.prepare (hm : Room m) (hn : InBlock m n) (hk : k ≤ cap m) (ha : Allowed m a)
    (h₀ : Lift n k r (orderPoly m k) (listPoly (retained m k a)) G H₀)
    (h : Raw m n k a H₀ H W) :
    ∃ D w, Prepared n k r (orderPoly m k) (listPoly (retained m k a))
      G (strongPoly m k) D w (delta m a / 2) := by
  obtain ⟨hH,hW,hd,hE,hb,hT⟩ := h
  have hH' : H.natDegree ≤ n-1 := by omega
  have hW' : W.natDegree ≤ n-1 := by omega
  have hg := hm.1
  cases r
  · have hh : 2 * pad m k (retained m k a) ∣ H-H₀ :=
      (mul_dvd_mul_right (⟨2,by norm_num⟩ : (2:ℤ[X]) ∣ 4) _).trans hd
    refine ⟨H,W.coeff,h₀.adjust hH' hh (by simp),hE,fun i _ => hb i,by simp,?_⟩
    rwa [word_of_coeff hn.pos hW']
  · have hr := pad_reverse hm hk (retained_sub_extra (by omega) ha.1)
    obtain ⟨D,hD,hq⟩ := average_four hr h₀.1 hH' (h₀.2.2.2 rfl) hd
    have he := average_exact hH' (raw_divides ⟨hH,hW,hd,hE,hb,hT⟩ h₀) hE hD
    refine ⟨D,(average k (n-1) W).coeff,h₀.adjust (average_le hH' hD) hq
      (fun _ => average_fixed hD),he,fun i _ => average_bound _ _ hb i,
      fun _ => average_reflects _ _ _,?_⟩
    rw [word_of_coeff hn.pos (average_degree k hW')]
    have hk' : k ≤ 2*block m := (hm.order_le hk).trans (by omega)
    exact average_match (table_monic (order_monic (by omega) hk') (list_monic _))
      (table_reciprocal (reverse_order (by omega) hk')
        (reverse_list _ fun _ hi => powers_primePow hi)) hH' hW' hD hT

theorem Space.prepared (hm : Space m) : PreparedAt m := by
  intro n k r hn a ha G h
  obtain ⟨H₀,h₀⟩ := h.odd_lift hm.room hn ha
  obtain ⟨H,W,hw⟩ := h.raw hm hn ha h₀
  exact hw.prepare hm.room hn h.2.1 ha h₀

/-- All lifted means and nonzero targets for the whole inner test. -/
theorem prepared_eventually : ∀ᶠ m : ℕ in Filter.atTop, PreparedAt m :=
  space_eventually.mono fun _ hm => hm.prepared

end
end Arithmetic
