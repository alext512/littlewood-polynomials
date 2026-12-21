import Arithmetic.PowerPrice
import Arithmetic.ScaledRound
import Arithmetic.Adjust

/-! Rounding relative to one given target on all previously unused
orders. The change for d vanishes at every other new order. -/
namespace Arithmetic
open Finset Filter Polynomial
noncomputable section

variable {m n k d e : ℕ} {a : ℝ} {z : ℂ} {H : ℤ[X]} {W : ℝ[X]}

theorem erase_target (hm : 2 ≤ m) (ha : Allowed m a)
    (hd : d ∈ extra m k \ retained m k a) :
    retained m k a ⊆ (extra m k).erase d := by
  intro i hi
  exact mem_erase.mpr ⟨fun h => (mem_sdiff.mp hd).2 (h ▸ hi),retained_sub_extra hm ha.1 hi⟩

theorem twenty_seven (hm : Room m) (hk : k ≤ cap m) (ha : Allowed m a)
    (hd : d ∈ extra m k \ retained m k a) :
    pad m k ((extra m k).erase d) * cyclotomic d ℤ =
      (X-1)^k * ∏ e ∈ extra m k, cyclotomic e ℤ ^ (mult m k e + 1) := by
  have := hm.1
  rw [← pad_insert (not_mem_erase _ _),insert_erase (mem_sdiff.mp hd).1]
  exact pad_eq hm hk ha (retained_sub_extra (by omega) ha.1) (Subset.refl _)

theorem one_change (hm : Space m) (hn : InBlock m n) (hk : k ≤ cap m) (ha : Allowed m a)
    (hd : d ∈ extra m k \ retained m k a) (A : ℝ[X]) :
    ∃ T : ℤ[X], T.natDegree < n ∧ 4 * pad m k ((extra m k).erase d) ∣ T ∧
      ∀ z, IsPrimitiveRoot z d →
        ‖aeval z T - eval z (A.map rC)‖ ≤ Real.exp (score k d + Grid.loss m) := by
  have ht := (mem_sdiff.mp hd).1
  have he := precise_scalar hm.room hk ha (erase_target hm.ge ha hd) (erase_subset _ _)
    (powers_primePow ht) (not_mem_erase _ _)
  obtain ⟨R,hr,hE⟩ := fourier_half_change (powers_primePow ht).pos he (ramScalar_pos _ _) A
  refine ⟨_,adjust_degree hm hn hk (erase_subset _ _) ht (not_mem_erase _ _) hr,
    dvd_mul_right _ _,fun z hz => ?_⟩
  apply (hE z hz).trans
  refine le_trans ?_ (evaluation_cost (s := (extra m k).erase d) hm.toRegular hk ht
    (erase_subset _ _))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num)
    (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

theorem zero_off (hd : d ∈ extra m k) (hne : d ≠ e)
    (ht : 4 * pad m k ((extra m k).erase e) ∣ H)
    (hz : IsPrimitiveRoot z d) : aeval z H = 0 := by
  have hc : cyclotomic d ℤ ∣ listPoly ((extra m k).erase e) :=
    dvd_prod_of_mem _ (mem_erase.mpr ⟨hne,hd⟩)
  exact (cyclo_dvd_iff (powers_primePow hd).pos hz _).mp
    ((dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hc _) _).trans ht)

theorem many_changes (hm : Space m) (hn : InBlock m n) (hk : k ≤ cap m) (ha : Allowed m a)
    (A : ℝ[X]) :
    ∃ T : ℤ[X], T.natDegree ≤ n-1 ∧ 4 * pad m k (retained m k a) ∣ T ∧
      ∀ d ∈ extra m k \ retained m k a, ∀ z, IsPrimitiveRoot z d →
        ‖aeval z T - eval z (A.map rC)‖ ≤ Real.exp (score k d + Grid.loss m) := by
  let s := extra m k \ retained m k a
  choose! T hT hdiv hcost using
    (fun d (hd : d ∈ s) => one_change hm hn hk ha hd A)
  refine ⟨∑ d ∈ s, T d,natDegree_sum_le_of_forall_le _ _ (fun d hd => by
    have := hT d hd; omega),dvd_sum ?_,?_⟩
  · intro d hd
    exact (mul_dvd_mul_left 4 (pad_dvd m k (erase_target hm.ge ha hd))).trans (hdiv d hd)
  · intro d hd z hz
    rw [_root_.map_sum,sum_eq_single_of_mem d hd]
    · exact hcost d hd z hz
    · intro e he hne
      exact zero_off (mem_sdiff.mp hd).1 hne.symm (hdiv e he) hz

theorem rounding_before_average (hm : Space m) (hn : InBlock m n) (hk : k ≤ cap m)
    (ha : Allowed m a) (hh : H.natDegree ≤ n-1) (W : ℝ[X]) :
    ∃ J : ℤ[X], J.natDegree ≤ n-1 ∧ 4 * pad m k (retained m k a) ∣ J-H ∧
      ∀ d ∈ extra m k \ retained m k a, ∀ z, IsPrimitiveRoot z d →
        ‖eval z ((J.map toReal - W).map rC)‖ ≤ Real.exp (score k d + Grid.loss m) := by
  obtain ⟨T,ht,hd,he⟩ := many_changes hm hn hk ha (W-H.map toReal)
  refine ⟨T+H,(natDegree_add_le _ _).trans (max_le ht hh),by rw [add_sub_cancel_right]; exact hd,?_⟩
  intro d h z hz
  have hc := he d h z hz
  rw [Polynomial.map_sub,rC_toReal,eval_sub,eval_toC,sub_sub_eq_add_sub] at hc
  rwa [Polynomial.map_sub,rC_toReal,eval_sub,eval_toC,_root_.map_add]

end
end Arithmetic
