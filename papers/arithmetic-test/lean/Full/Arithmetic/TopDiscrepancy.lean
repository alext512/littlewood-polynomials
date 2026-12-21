import Arithmetic.IntegerTarget
import Arithmetic.SimultaneousRound

/-! The leading term of the normalized discrepancy is exactly the
one in (31). The changes that secure exact order preserve (28). -/
namespace Arithmetic.Legendre
open Polynomial Finset Filter
noncomputable section

variable {m n k : ℕ} {a c t : ℝ} {D H G : ℤ[X]} {w : ℕ → ℝ} {r : Bool}

def topBudget (m k : ℕ) :=
  4 * normFactor k * ((2*k).choose k:ℝ) * (k.factorial:ℝ) * scalarProduct m k (extra m k)

theorem discrepancy (hn : 0 < n) (hD : D.natDegree ≤ n-1)
    (hd : (X-1)^k ∣ D) {W : ℝ[X]} (hW : W.natDegree < n) (hw : (X-1)^k ∣ W)
    (hc : |powerMoment n k (D.map toReal) - powerMoment n k W| ≤ 4 * step m k (extra m k)) :
    |moment n k (D.map toReal) - moment n k W| ≤ topBudget m k / (n:ℝ)^(k+1) := by
  rw [moment_adjust (natDegree_map_le.trans_lt (hD.trans_lt (by omega))) hW (maps_low hd) hw,
    abs_div,abs_pow,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n),abs_mul,abs_of_pos (L_positive _)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (mul_le_mul_of_nonneg_left hc (L_positive k).le).trans_eq ?_
  rw [L_coeff,topBudget,step]
  ring

theorem near_preserved (hd : 2 * pad m k (extra m k) ∣ D-H)
    (hh : NearMeans m n k a t H w) : NearMeans m n k a t D w := by
  intro d h z hz
  have hc : cyclotomic d ℤ ∣ listPoly (extra m k) :=
    dvd_prod_of_mem _ (mem_sdiff.mp h).1
  have he := (cyclo_dvd_iff (powers_primePow (mem_sdiff.mp h).1).pos hz _).mp
    ((dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hc _) _).trans hd)
  rw [_root_.map_sub,sub_eq_zero] at he
  have hu := hh d h z hz
  rw [Polynomial.map_sub,rC_toReal,eval_sub,eval_toC,he]
  rwa [Polynomial.map_sub,rC_toReal,eval_sub,eval_toC] at hu

theorem target (hm : Room m) (hn : InBlock m n) (hk : k ≤ cap m) (ha : Allowed m a)
    (hH : Lift n k r (orderPoly m k) (listPoly (retained m k a)) G H)
    (hw : Realizes n (orderPoly m k) (listPoly (retained m k a)) G w)
    (hh : NearMeans m n k a t H w) :
    ∃ D, Lift n k r (orderPoly m k) (listPoly (retained m k a)) G D ∧
      2 * pad m k (extra m k) ∣ D-H ∧ ¬(X-1)^(k+1) ∣ D ∧
      powerMoment n k (D.map toReal) ≠ 0 ∧ NearMeans m n k a t D w ∧
      |moment n k (D.map toReal) - moment n k (wordPoly ℝ n w)| ≤
        topBudget m k / (n:ℝ)^(k+1) := by
  have hg := hm.1
  have hs := retained_sub_extra (k := k) (by omega) ha.1
  obtain ⟨J,hJ,hdiv,he,hc⟩ := close_integer hm hn hk ha hs (Subset.refl _)
    (powerMoment n k (wordPoly ℝ n w)) hH.1
  obtain ⟨D,hD,hd,hx,hp⟩ := average_target hn.pos (pad_reverse hm hk (Subset.refl _)) hs
    hH hJ hdiv he
  have h0 := hn.pos
  have hq : (X-1)^k ∣ D := (dvd_mul_right _ _).trans hD.dvd
  have hv : (X-1)^k ∣ wordPoly ℝ n w :=
    (maps_low (show (X-1)^k ∣ orderPoly m k from dvd_mul_right _ _)).trans hw.order_dvd
  exact ⟨D,hD,hd,hx,power_nonzero
    (natDegree_map_le.trans_lt (hD.1.trans_lt (by omega))) (maps_low hq) (maps_exact hx),
    near_preserved hd hh,discrepancy h0 hD.1 hq ((word_degree _ _).trans_lt (by omega)) hv
      (by rwa [hp])⟩

end
end Arithmetic.Legendre
