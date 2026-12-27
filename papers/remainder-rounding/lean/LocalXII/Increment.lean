import LocalXII.Integral
import LocalXII.Neighbor

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

variable {s D j : ℕ} {b : ℕ → ℕ} {z : ℂ}

theorem jet_two (z : ℂ) (j : ℕ) (Q : ℤ[X]) :
    jet z j ((2*Q).map toC) = 2 * jet z j (Q.map toC) := by
  rw [Polynomial.map_mul,Polynomial.map_ofNat,show (2:ℂ[X]) = C 2 by rw [_root_.map_ofNat],jet_C_mul]

theorem radius_map (bad : Option ℂ) (f : ℂ → ℂ) :
    roundingRadius (bad.map f) = roundingRadius bad := by
  cases bad <;> rfl

/-- At one, one value of the *increment* may be forbidden. No change of
the earlier jets is required. With no exclusion this is nearest rounding. -/
theorem round_increment (hs : s ∈ Icc 1 D) (b : ℕ → ℕ) (A : ℝ[X]) (bad : Option ℂ) :
    ∃ R : ℤ[X], R.natDegree < s.totient ∧
      (∀ z, IsPrimitiveRoot z s → ‖jet z (b s) ((2*(layers D b*R)).map toC) -
        jet z (b s) (A.map rC)‖ ≤ 2 * (fee b D s:ℝ) * (s.totient * roundingRadius bad)) ∧
      (∀ c, s = 1 → bad = some c → jet 1 (b s) ((2*(layers D b*R)).map toC) ≠ c) := by
  let k := fee b D s
  have pos := (mem_Icc.mp hs).1
  have pf : 0 < k := fee_pos pos b D
  have pn : (2*(k:ℂ)) ≠ 0 := mul_ne_zero (by norm_num) (by exact_mod_cast pf.ne')
  let B := (C (2*(k:ℝ))⁻¹ * hasseDeriv (b s) A) %ₘ cyclotomic s ℝ
  have hB : B.natDegree < s.totient := rem_degree pos _
  obtain ⟨U,hU,bnd,away⟩ := grid_round hB (bad.map (fun x => x/(2*k)))
  rw [radius_map] at bnd
  obtain ⟨R,hR,eq⟩ := integral_step hs b U
  refine ⟨R,hR,fun z hz => ?_,fun c one picked => ?_⟩
  · have hh := (real_coeff_bound bnd).eval
      ((natDegree_map_le.trans (natDegree_sub_le _ _)).trans_lt
       (max_lt (natDegree_map_le.trans_lt hU) hB)) (primitive_norm pos hz)
    have v : jet z (b s) ((2*(layers D b*R)).map toC) - jet z (b s) (A.map rC) =
        (2*(k:ℂ)) * eval z ((U.map toReal - B).map rC) := by
      rw [jet_two,eq z hz,jet,hasse_map,Polynomial.map_sub,rC_toReal,eval_sub]
      unfold B
      rw [eval_rem rC _ pos hz,Polynomial.map_mul,map_C,eval_mul,eval_C,_root_.map_inv₀,
        _root_.map_mul,map_ofNat,map_natCast]
      change 2 * ((k:ℂ) * _) - _ = _
      rw [← mul_assoc,mul_sub,← mul_assoc, mul_inv_cancel₀ pn,one_mul]
    rw [v,norm_mul,norm_mul,Complex.norm_natCast,show ‖(2:ℂ)‖ = 2 by norm_num]
    exact mul_le_mul_of_nonneg_left hh (by positivity)
  · have prim : IsPrimitiveRoot (1:ℂ) s := by rw [one]; exact IsPrimitiveRoot.one
    rw [jet_two,eq _ prim,← mul_assoc]
    have hn := away (c/(2*k)) (by simp [picked])
    exact fun h => hn ((eq_div_iff pn).mpr ((mul_comm _ _).trans h))

end
end LocalXII
