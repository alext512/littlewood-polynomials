import Arithmetic.CorrectedMeans

/-! The quantitative lift before taking signs, with both the original
means and the correction. The exceptional set argument also uses this
stage without any probability calculation. -/
namespace Arithmetic.Legendre
open Polynomial Finset Filter
noncomputable section

theorem correction {η : ℝ} (hη : 0 < η) :
    ∀ᶠ m : ℕ in atTop, ∀ n k r a c G, InBlock m n → Allowed m a →
      Success m n k r a c G →
      ∃ (D : ℤ[X]) (w v : ℕ → ℝ),
        (∀ j < n, |w j| ≤ c) ∧ (r = true → Reflects n k w) ∧
        Realizes n (orderPoly m k) (listPoly (retained m k a)) G w ∧
        Lift n k r (orderPoly m k) (listPoly (retained m k a)) G D ∧
        ¬(X-1)^(k+1) ∣ D ∧ powerMoment n k (D.map toReal) ≠ 0 ∧
        (∀ j < n, |v j - w j| ≤ η * delta m a) ∧ (r = true → Reflects n k v) ∧
        (strongPoly m k).map toReal ∣ wordPoly ℝ n v-D.map toReal := by
  filter_upwards [regular_eventually,eventually_ge_atTop 32768,poly_le_block 36,
    target_uniform (by norm_num : (0:ℝ) < 1/4),cost_small hη] with m hm hm' hl ht hh
  intro n k r a c G hn ha h
  obtain ⟨D,w,hw,hr,hg,hD,he,hp,hc,hv,_,hb⟩ := ht n k r a c G hn ha h
  obtain ⟨B,hB,hb',ha'⟩ := do_interpolate hm hm' hn (hl.trans hn.1) ha h.1 h.2.1
    hg hD hc (hv.trans hb)
  obtain ⟨v,hv',hr',hmatch⟩ := corrected hm hn h.2.1 hD hr hB hb' ha'
  exact ⟨D,w,v,hw,hr,hg,hD,he,hp,fun j hj => (hv' j hj).trans (hh n hn a),hr',hmatch⟩

theorem prepared : ∀ᶠ m : ℕ in atTop, PreparedAt m := by
  filter_upwards [correction (by norm_num : (0:ℝ) < 1/2)] with m hm
  intro n k r hn a ha G h
  obtain ⟨D,w,v,hw,_,_,hD,he,_,hc,hr,hmatch⟩ := hm n k r a _ G hn ha h
  refine ⟨D,v,hD,he,?_,hr,hmatch⟩
  intro j hj
  have hh := abs_sub_abs_le_abs_sub (v j) (w j)
  linarith only [hh,hc j hj,hw j hj,delta_le_margin m a]

end
end Arithmetic.Legendre
