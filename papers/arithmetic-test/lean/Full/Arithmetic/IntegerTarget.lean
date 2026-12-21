import Arithmetic.PowerStep

/-! A nonzero integer power target within one doubled step of any
real target. This includes a real target of zero. -/
namespace Arithmetic.Legendre
open Polynomial Finset
noncomputable section

variable {m n k : ℕ} {a : ℝ} {D J H G : ℤ[X]} {s : Finset ℕ} {r : Bool}

theorem close_integer (hm : Room m) (hn : InBlock m n) (hk : k ≤ cap m) (ha : Allowed m a)
    (hs : retained m k a ⊆ s) (ht : s ⊆ extra m k) (t : ℝ)
    (hH : H.natDegree ≤ n-1) :
    ∃ J : ℤ[X], J.natDegree ≤ n-1 ∧ 4 * pad m k s ∣ J-H ∧ ¬(X-1)^(k+1) ∣ J ∧
      |powerMoment n k (J.map toReal) - t| ≤ 4 * step m k s := by
  let v := (t-powerMoment n k (H.map toReal)) / step m k s
  obtain ⟨z,hz,hJ⟩ := choose_adjacent (pad_exact hm hk ha hs ht) H v
  have hp := pad_degree hm hk ht
  have he := hm.2.2.trans hn.1
  have hx : 4*pad m k s*C z = pad m k s * C (4*z) := by
    rw [_root_.map_mul,_root_.map_ofNat]
    ring
  refine ⟨_,?_,?_,hJ,?_⟩
  · rw [hx]
    exact (natDegree_add_le _ _).trans (max_le hH (natDegree_mul_le.trans
      (by rw [natDegree_C]; omega)))
  · rw [add_sub_cancel_left]
    exact dvd_mul_right _ _
  · rw [Polynomial.map_add,power_add,hx,scalar_step hm hn hk ha hs ht,Int.cast_mul,
      Int.cast_ofNat]
    have hs0 := step_pos m k s
    have hu := mul_le_mul_of_nonneg_right hz hs0.le
    rw [← abs_of_pos hs0,← abs_mul,abs_of_pos hs0] at hu
    unfold v at hu
    rw [sub_mul,div_mul_cancel₀ _ hs0.ne'] at hu
    convert hu using 2
    ring

theorem average_target (hn : 0 < n) (hp : (pad m k s).reverse =
      C ((-1:ℤ)^k) * pad m k s) (hs : retained m k a ⊆ s)
    (hH : Lift n k r (orderPoly m k) (listPoly (retained m k a)) G H)
    (hJ : J.natDegree ≤ n-1) (hd : 4 * pad m k s ∣ J-H)
    (he : ¬(X-1)^(k+1) ∣ J) :
    ∃ D, Lift n k r (orderPoly m k) (listPoly (retained m k a)) G D ∧
      2 * pad m k s ∣ D-H ∧ ¬(X-1)^(k+1) ∣ D ∧
      powerMoment n k (D.map toReal) = powerMoment n k (J.map toReal) := by
  have hd' : orderPoly m k ∣ J-H :=
    (dvd_mul_right _ (listPoly s)).trans ((dvd_mul_left _ _).trans hd)
  have hc : orderPoly m k ∣ J := by simpa using dvd_add hd' hH.dvd
  have hj : (X-1)^k ∣ J := (dvd_mul_right _ _).trans hc
  by_cases hr : r = true
  · obtain ⟨D,hD,ha'⟩ := average_four hp hH.1 hJ (hH.2.2.2 hr) hd
    exact ⟨D,hH.adjust (average_le hJ hD)
      ((mul_dvd_mul_left 2 (pad_dvd m k hs)).trans ha') (fun _ => average_fixed hD),
        ha',average_exact hJ hj he hD,same_power hn hJ hj hD⟩
  · have hh : 2 * pad m k s ∣ J-H :=
      (mul_dvd_mul_right (⟨2,by norm_num⟩ : (2:ℤ[X]) ∣ 4) _).trans hd
    exact ⟨J,hH.adjust hJ ((mul_dvd_mul_left 2 (pad_dvd m k hs)).trans hh)
      (fun h => (hr h).elim),hh,he,rfl⟩

end
end Arithmetic.Legendre
