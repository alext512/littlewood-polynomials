import XII.AllMargins
import XII.Endpoints
import XII.Storage

/-! The common test at every requested order, prior to finite size guards. -/
namespace XII
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

variable {n k d j : ℕ} {c : ℝ} {H : ℤ[X]} {W : ℝ[X]} {z : ℂ}

theorem raw_formula (hk : 0 < k) (hn : k < n) :
    modulus n k = layers (384*k) (Compute.count n k) := by
  rw [modulus,(raw_cover hk hn).finite_product,funext (Compute.count_eq hk hn)]

theorem raw_row (hk : 0 < k) (hn : k < n) (hd : 0 < d) :
    cyclotomic d ℤ ^ copies n k d ∣ modulus n k := by
  rw [modulus,(raw_cover hk hn).finite_product,layers]
  by_cases hu : d ≤ 384*k
  · exact dvd_prod_of_mem _ (mem_Icc.mpr ⟨hd,hu⟩)
  rw [raw_cover hk hn _ (lt_of_not_ge hu),pow_zero]
  exact one_dvd _

theorem raw_at_one (hk : 0 < k) (hn : k < n) : (X-1)^k ∣ modulus n k := by
  simpa only [copies_one,cyclotomic_one] using raw_row hk hn Nat.one_pos

theorem raw_reciprocal (hk : 0 < k) (hn : k < n) :
    (modulus n k).reverse = C ((-1:ℤ)^k) * modulus n k := by
  rw [modulus,(raw_cover hk hn).finite_product,F167.layers_reverse (by omega),copies_one]

theorem Common.lower_all (h : Common n k H W c) (hk : 0 < k) (hn : k < n) :
    (X-1)^k ∣ W := by
  have he := dvd_add ((Polynomial.map_dvd toReal (raw_at_one hk hn)).trans h.agree)
    (Polynomial.map_dvd toReal h.order)
  rwa [sub_add_cancel,Polynomial.map_pow,Polynomial.map_sub,map_X,Polynomial.map_one] at he

theorem Common.jet_all (h : Common n k H W c) (hk : 0 < k) (hn : k < n)
    (hd : 0 < d) (hz : IsPrimitiveRoot z d) (hj : j < copies n k d) :
    aeval z (hasseDeriv j W) = aeval z (hasseDeriv j H) := by
  have hu := Polynomial.map_dvd toReal (raw_row hk hn hd)
  rw [Polynomial.map_pow,map_cyclotomic] at hu
  exact same_hasse hd hz (hu.trans h.agree) hj

theorem Common.symmetrize_all (h : Common n k H W c) (hk : 0 < k) (hn : k < n)
    (hm : Mirror n k H.coeff) :
    Common n k H (average n k W) c ∧
      F167.reflects n (((-1:ℤ)^k:ℤ):ℝ) (average n k W).coeff := by
  have hg := h.gradeZ
  have ht := (turn_fixed_iff (hk.trans hn) (by omega : H.natDegree ≤ n-1)).mpr hm
  exact ⟨⟨hg,avg_degree h.gradeR _,h.odd,h.order,avg_box h.box _,
    avg_agree (raw_monic hk hn) (raw_reciprocal hk hn) h.gradeR hg
      (by rw [ht,two_mul]) h.agree⟩,avg_reflection W n k⟩

end
end XII
