import Arithmetic.InnerMeans
import Arithmetic.Refine

/-! Uniform small ratio of the two margins and classwise (33)
via the interpolated lift, before taking signs. -/
namespace Arithmetic.Legendre
open Polynomial Finset Filter
noncomputable section

theorem coarse_ratio {η : ℝ} (hη : 0 < η) :
    ∀ᶠ m : ℕ in atTop, ∀ a : ℝ, 1/8 ≤ a → margin m (eps m) ≤ η * delta m a := by
  filter_upwards [eventually_ge_atTop 2,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (64/η))] with m hm ht
  intro a ha
  have hw : 1/16 ≤ a-eps m := by linarith [eps_le hm]
  have hs := scale_pos (by omega : 0 < m)
  have he : 2/η ≤ Real.exp ((a-eps m)*scale m) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    rw [show (2:ℝ)/η = (64/η)/32 by ring]
    linarith [scale_half m,mul_le_mul_of_nonneg_right hw hs.le]
  refine (margin_lt m (eps m)).le.trans ?_
  apply le_of_mul_le_mul_left _ (by exact_mod_cast block_pos m : (0:ℝ) < block m)
  rw [mul_left_comm,mul_left_comm _ η,delta_exp,delta_exp]
  have hx := (div_le_iff₀ hη).mp he
  refine (mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le).trans_eq ?_
  rw [mul_comm _ η,mul_assoc,← Real.exp_add]
  congr 2
  ring

theorem thirty_three :
    ∀ᶠ m : ℕ in atTop, ∀ n k r a, InBlock m n → Allowed m a → 1/8 ≤ a →
      (∀ G, Success m n k r a (1-margin m a) G →
        ∃ Q, listPoly (retained m k a) ∣ Q-G ∧
          Success m n k r (eps m) (1-margin m (eps m)) Q) ∧
      (Box m n k r a (1-margin m a) → Inner m n k r) ∧
      (Outer m n k r → Box m n k r a 1) := by
  filter_upwards [regular_eventually,prepared,coarse_ratio (by norm_num : (0:ℝ) < 1/2)]
    with m hm hp hd
  intro n k r a hn ha hc
  have hg := hm.ge
  have ht (G : ℤ[X]) (h : Success m n k r a (1-margin m a) G) :
      ∃ Q, listPoly (retained m k a) ∣ Q-G ∧
          Success m n k r (eps m) (1-margin m (eps m)) Q := by
    obtain ⟨H,w,hp'⟩ := hp n k r hn a ha G h
    have hk : k ≤ 2*block m := (hm.room.order_le h.2.1).trans (by omega)
    have he : pad m k (retained m k (eps m)) ∣ strongPoly m k :=
      (pad_dvd m k (retained_sub_extra hg le_rfl)).trans (table_dvd _ _)
    obtain ⟨Q,hQ,hf⟩ := hp'.refine_class hn.pos (order_monic (by omega) hk)
      (reverse_order (by omega) hk) (fun i hi => (powers_primePow hi).pos)
      he (c := 1-margin m (eps m)) (by linarith [hd a hc])
    exact ⟨Q,hQ,h.1,h.2.1,hf⟩
  refine ⟨ht,?_,fun h => Box.coarsen (by omega) (eps_pos hm.ge) ha.1 h⟩
  rintro ⟨G,hG⟩
  obtain ⟨Q,_,hQ⟩ := ht G hG
  exact ⟨Q,hQ⟩

end
end Arithmetic.Legendre
