import XII.Jets
import Arithmetic.Divisors

/-! Strict forcing for signs and for a common pass. Reduction at two gives rejection criteria. -/
namespace XII
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

variable {n k d j : ℕ} {c : ℝ} {H : ℤ[X]} {W : ℝ[X]}

theorem force_cutoff (hk : 0 < k) (hn : k < n) (hd : IsPrimePow d) (hb : 0 < b n k d) :
    d ≤ 4*k := by
  have hh := (b_pos hk hn.le).mp hb
  have he : level (2*k) ≤ score (2*k) d := by
    have hu : 2*(2*(k:ℝ)) ≤ (n:ℝ)^2 := by
      exact_mod_cast (show 2*(2*k) ≤ n^2 by nlinarith [Nat.sub_add_cancel hk])
    have hl := Real.log_le_log (by positivity) hu
    rw [Real.log_pow,Nat.cast_ofNat] at hl
    rw [level,score_eq,Nat.cast_mul,Nat.cast_ofNat]
    rw [score_eq] at hh
    linarith
  exact (cutoff_power (by omega) hd he).trans (by omega)

theorem force_support (hk : 0 < k) (hn : k < n) : F167.Supported (force n k) (4*k) := by
  intro d hd
  rw [force,if_neg (by omega : d ≠ 1)]
  split_ifs with hp
  · exact Nat.eq_zero_of_not_pos fun h => (not_le_of_gt hd) (force_cutoff hk hn hp h)
  rfl

theorem force_formula (hk : 0 < k) (hn : k < n) :
    forcedPoly n k = (X-1)^k *
      ∏ d ∈ (others k).filter IsPrimePow, cyclotomic d ℤ ^ b n k d := by
  have h1 : 1 ∈ Icc 1 (4*k) := mem_Icc.mpr ⟨le_rfl,by omega⟩
  rw [forcedPoly,(force_support hk hn).finite_product,layers,← mul_prod_erase _ _ h1,
    force_one,cyclotomic_one,prod_filter]
  congr 1
  apply prod_congr rfl
  intro d hd
  rw [force,if_neg (mem_erase.mp hd).1]
  split <;> simp

theorem forced_of_rows (hk : 0 < k) (hn : k < n) (ho : (X-1)^k ∣ H)
    (hu : ∀ d, IsPrimePow d → cyclotomic d ℤ ^ b n k d ∣ H) :
    forcedPoly n k ∣ H := by
  rw [forcedPoly,(force_support hk hn).finite_product,layers]
  apply cyclo_prod_dvd
  intro d _
  rw [force]
  split_ifs with e hp
  · rw [e,cyclotomic_one]
    exact ho
  · exact hu d hp
  simp

/-- (7) for every feasible request, prior to the finite size guards. -/
theorem Littlewood.forced (h : Littlewood n H) (hk : 0 < k) (hn : k < n)
    (ho : (X-1)^k ∣ H) : forcedPoly n k ∣ H := by
  refine forced_of_rows hk hn ho ?_
  intro d hd
  refine force_row hn.le hd ho ?_
  intro z hz j _
  have hs : Obstruction.Signs n H.coeff := h.2
  have ht := hasse_bound hs j (primitive_norm hd.pos hz)
  have he : Obstruction.polynomial n H.coeff = H := F167.on_sites h.1
  rwa [he] at ht

theorem Common.forced (h : Common n k H W c) (hr : Range n k) (hc : c ≤ 1) :
    forcedPoly n k ∣ H := by
  refine forced_of_rows hr.pos hr.order h.order ?_
  intro d hd
  refine force_row hr.order.le hd h.order ?_
  intro z hz j hj
  rw [← h.jet hr hd.pos hz (hj.trans_le (hr.free hd).1)]
  exact real_hasse_le h.gradeR h.box hc (primitive_norm hd.pos hz) j

theorem odd_two {a : ℤ} (ha : Odd a) : modTwo a = 1 := by
  obtain ⟨t,rfl⟩ := ha
  rw [_root_.map_add,_root_.map_mul,_root_.map_one,show modTwo 2 = 0 by decide,zero_mul,zero_add]

theorem odd_whole (hg : H.natDegree < n) (ho : ∀ i < n, Odd (H.coeff i)) :
    H.map modTwo = ones (ZMod 2) n := by
  conv_lhs => rw [← F167.on_sites hg]
  rw [word_map,← word_const]
  exact sum_congr rfl fun j hj => by simp only [odd_two (ho j (mem_range.mp hj))]

theorem Littlewood.parity (h : Littlewood n H) (hk : 0 < k) (hn : k < n)
    (ho : (X-1)^k ∣ H) : (forcedPoly n k).map modTwo ∣ ones (ZMod 2) n := by
  rw [← odd_whole h.1 h.odd]
  exact Polynomial.map_dvd _ (h.forced hk hn ho)

theorem Common.parity (h : Common n k H W c) (hr : Range n k) (hc : c ≤ 1) :
    (forcedPoly n k).map modTwo ∣ ones (ZMod 2) n := by
  rw [← odd_whole h.gradeZ h.odd]
  exact Polynomial.map_dvd _ (h.forced hr hc)

theorem Littlewood.odd_power (h : Littlewood n H) (hk : 0 < k) (hn : k < n)
    (ho : (X-1)^k ∣ H) (hd : IsPrimePow d) (he : ¬2 ∣ d)
    (hu : Real.log n < score k d) : d ∣ n := by
  have hb := (b_pos hk hn.le).mpr hu
  have hw : cyclotomic d ℤ ∣ forcedPoly n k := by
    rw [forcedPoly,(force_support hk hn).finite_product,layers]
    have hv : d ∈ Icc 1 (4*k) := mem_Icc.mpr ⟨hd.pos,force_cutoff hk hn hd hb⟩
    refine dvd_trans ?_ (dvd_prod_of_mem (fun i => cyclotomic i ℤ ^ force n k i) hv)
    dsimp only
    rw [force_pp hd]
    exact dvd_pow_self _ hb.ne'
  have ht := Polynomial.map_dvd modTwo hw
  rw [map_cyclotomic] at ht
  exact odd_cyclo_dvd hd.pos he (ht.trans (h.parity hk hn ho))

end
end XII
