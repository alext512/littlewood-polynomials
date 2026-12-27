import LocalXII.Totient
import LocalXII.TheoremD

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Spec

variable {n k D s : ℕ}

theorem K_large (k : ℕ) : 2*k ≤ K k :=
  Nat.le_self_pow (by decide : 6 ≠ 0) _

theorem k_lt (hk : 0 < k) : k < K k := lt_of_lt_of_le (by omega) (K_large k)

theorem K_pos (hk : 0 < k) : 0 < K k := hk.trans (k_lt hk)

theorem D₀_cover (hk : 0 < k) : 2 * K k ^ 2 ≤ D₀ k := by
  unfold D₀
  have := K_pos hk
  gcongr <;> first | assumption | decide

theorem K_le_D₀ (hk : 0 < k) : K k ≤ D₀ k :=
  ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans
    (Nat.le_mul_of_pos_left _ (by decide))).trans (D₀_cover hk)

theorem D₀_two (hk : 0 < k) : 2 ≤ D₀ k :=
  (show 2 ≤ 2*k by omega).trans ((K_large k).trans (K_le_D₀ hk))

theorem D₀_bound (hk : 0 < k) : D₀ k ≤ (2*k)^20 := by
  rw [D₀,K,← pow_mul,show 20 = 2+6*3 by decide,pow_add]
  exact Nat.mul_le_mul_right _ (show (2:ℕ)^2 ≤ _ from
    Nat.pow_le_pow_left (by omega) _)

theorem dominates (n s : ℕ) (hk : 0 < k) : b n k s ≤ heavy (K k) s := by
  by_cases z : b n k s = 0
  · simp [z]
  by_cases o : s = 1
  · simpa [o,heavy] using (k_lt hk).le
  obtain ⟨pp,_,le⟩ := b_act hk o (Nat.pos_of_ne_zero z)
  apply (Nat.le_div_iff_mul_le (Nat.totient_pos.mpr pp.pos)).mpr
  apply (Nat.mul_le_mul (b_size n s hk) ((Nat.totient_le s).trans le)).trans
  rw [K,radius,show 6=2+4 by decide,pow_add]
  exact Nat.mul_le_mul_right _ (by nlinarith)

theorem shield_shared (n : ℕ) (hk : 0 < k) :
    shared (b n k) (heavy (K k)) = b n k :=
  funext fun s => min_eq_left (dominates n s hk)

theorem covered (hk : 0 < k) (le : D₀ k ≤ D) : Supported (heavy (K k)) D :=
  fun _ hs => support_heavy (((D₀_cover hk).trans le).trans_lt hs)

theorem shield_size (hk : 0 < k) :
    (layers (D₀ k) (heavy (K k))).natDegree ≤ D₀ k := by
  have eq := (covered hk le_rfl).finite_product.symm.trans
    ((show Supported (heavy (K k)) (2*K k^2) from fun _ h => support_heavy h).finite_product)
  rw [eq,layer_size]
  refine (sum_le_card_nsmul _ _ (K k) (fun d _ => Nat.div_mul_le_self _ _)).trans ?_
  rw [smul_eq_mul,Nat.card_Icc]
  simp only [Nat.add_sub_cancel]
  rw [D₀]
  nlinarith

end Spec

end
end LocalXII
