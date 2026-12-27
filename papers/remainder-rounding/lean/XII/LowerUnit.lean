import XII.Units

/-! For every smaller divisor of Q, the unit discards only a bounded residual power of 1−ζ. -/
namespace XII
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

variable {Q t D p a j : ℕ} {H G V U : ℤ[X]} {z : ℂ} {m : ℕ → ℕ}

theorem ram_associated (hq : IsPrimePow Q) (hd : t ∣ Q) (he : Q ≠ t)
    (hz : IsPrimitiveRoot z Q) :
    AssociatedAt z (aeval z (cyclotomic t ℤ)) ((1-z)^t.totient) := by
  obtain ⟨p,i,hp,rfl⟩ := power_cases hq
  obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow hp).mp hd
  exact smaller_associate hp (lt_of_le_of_ne hj (fun h => he (congrArg (p^·) h.symm))) hz

theorem lower_key (hq : IsPrimePow Q) (hd : t ∣ Q) (he : Q ≠ t) (m : ℕ → ℕ) :
    Q.minFac^(t.totient*m t / Q.totient) ≤ F167.factor m Q t := by
  have hn : ¬Q ∣ t := fun h => he (Nat.dvd_antisymm h hd)
  have hi := Nat.div_dvd_of_dvd hd
  have hx : Q/t ≠ 1 := by
    intro h
    exact he (by simpa only [h,mul_one] using (Nat.mul_div_cancel' hd).symm)
  have hp := hq.dvd hi hx
  have hφ := Nat.totient_pos.mpr hq.pos
  have hv : (0:ℝ) < Q.totient := by exact_mod_cast hφ
  have hle : (t.totient:ℝ) ≤ Q.totient := by
    exact_mod_cast Nat.le_of_dvd hφ (Nat.totient_dvd_of_dvd hd)
  rw [F167.factor,F167.primeRatio,if_neg (fun h => hn h.1),if_pos ⟨hd,hp⟩,
    pp_base hp hq hi,min_eq_right ((div_le_one hv).mpr hle)]
  apply Nat.pow_le_pow_right (Nat.minFac_pos _)
  let e := ⌈(m t : ℝ) * ((t.totient:ℝ)/Q.totient)⌉₊
  have hb : (m t:ℝ) * ((t.totient:ℝ)/Q.totient) ≤ e := Nat.le_ceil _
  rw [← mul_div_assoc,div_le_iff₀ hv,mul_comm (m t:ℝ)] at hb
  rw [mul_comm (e:ℝ)] at hb
  exact Nat.div_le_of_le_mul (by exact_mod_cast hb : t.totient*m t ≤ Q.totient*e)

theorem lower_unit (hq : IsPrimePow Q) (hd : t ∣ Q) (he : Q ≠ t)
    (m : ℕ → ℕ) :
    ∃ V, UnitAt Q V ∧ ∀ w : ℂ, IsPrimitiveRoot w Q →
      ‖aeval w (cyclotomic t ℤ ^ m t * V)‖ ≤ (F167.factor m Q t:ℝ)*2^Q := by
  let z := Complex.exp (2 * Real.pi * Complex.I / Q)
  have hz : IsPrimitiveRoot z Q := Complex.isPrimitiveRoot_exp Q hq.ne_zero
  let j := t.totient * m t
  let G := (Q.minFac:ℤ[X])^(j/Q.totient)*(1-X)^(j%Q.totient)
  have hG (w : ℂ) : aeval w G =
      (Q.minFac:ℂ)^(j/Q.totient)*(1-w)^(j%Q.totient) := by
    unfold G
    rw [_root_.map_mul,_root_.map_pow,_root_.map_pow,
      _root_.map_sub,map_one,aeval_X,map_natCast]
  have hu : AssociatedAt z (aeval z (cyclotomic t ℤ ^ m t)) (aeval z G) := by
    have hh := (ram_associated hq hd he hz).pow (m t)
    rw [← pow_mul] at hh
    rw [_root_.map_pow,hG]
    exact hh.trans (euclidean_associate hq hz j)
  have hn : aeval z G ≠ 0 := by
    rw [hG]
    exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast (Nat.minFac_pos Q).ne'))
      (pow_ne_zero _ (sub_ne_zero.mpr (hz.ne_one hq.one_lt).symm))
  obtain ⟨V,hV,hv⟩ := associate_unit hq.pos hz hu hn
  refine ⟨V,hV,fun w hw => ?_⟩
  rw [hv w hw,hG,norm_mul,norm_pow,norm_pow,Complex.norm_natCast]
  refine mul_le_mul (by exact_mod_cast lower_key hq hd he m) ?_ (by positivity)
    (by positivity)
  have hh : ‖1-w‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one,primitive_norm hq.pos hw]; norm_num)
  exact (pow_le_pow_left₀ (norm_nonneg _) hh _).trans (pow_le_pow_right₀ (by norm_num)
    ((Nat.mod_lt j (Nat.totient_pos.mpr hq.pos)).le.trans (Nat.totient_le Q)))

def shortUnit (Q t : ℕ) : ℝ := if t ≤ Q then 2^Q else 1

theorem row_unit (hq : IsPrimePow Q) (ht : 0 < t) (he : Q ≠ t) (m : ℕ → ℕ) :
    ∃ V, UnitAt Q V ∧ ∀ w : ℂ, IsPrimitiveRoot w Q →
      ‖aeval w (cyclotomic t ℤ ^ m t * V)‖ ≤ (F167.factor m Q t:ℝ)*shortUnit Q t := by
  by_cases hd : t ∣ Q
  · rw [shortUnit,if_pos (Nat.le_of_dvd hq.pos hd)]
    exact lower_unit hq hd he m
  obtain ⟨V,hV,hu⟩ := outer_unit hq.pos ht hd m
  refine ⟨V,hV,fun w hw => ?_⟩
  rw [hu w hw,Complex.norm_natCast]
  apply le_mul_of_one_le_right (by positivity)
  unfold shortUnit
  split
  · exact one_le_pow₀ (by norm_num)
  exact le_rfl

end
end XII
