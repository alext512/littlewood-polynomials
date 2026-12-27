import XII.Tone

/-! Half-period reversal and fiber cancellation for the chosen frequency. -/
namespace XII
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

variable {P Z p n k t : ℕ} {u : ℕ → ℂ} {z : ℂ}

theorem Edge.p_divides (h : Edge P n k Z) : P ∣ reservedTime P Z := by
  unfold reservedTime
  split_ifs with he
  · exact (h.half he).trans (Nat.div_dvd_of_dvd h.dyad.even)
  exact dvd_mul_right _ _

theorem Edge.z_divides (P Z : ℕ) : Z ∣ reservedTime P Z := by
  unfold reservedTime
  split
  · exact dvd_rfl
  exact dvd_mul_left _ _

theorem Edge.periodic (h : Edge P n k Z) : Function.Periodic (pulse P Z) (reservedTime P Z) := by
  intro i
  rw [pulse,pulse,pattern,pattern,cyclic (mask_period P) h.p_divides i,
    cyclic h.dyad.period (Edge.z_divides _ _) i]

theorem Edge.half_flip (h : Edge P n k Z) (hp : IsPrimePow P) (i : ℕ) :
    pulse P Z (i+reservedTime P Z/2) = -pulse P Z i := by
  have he : P ∣ reservedTime P Z/2 := by
    unfold reservedTime
    split_ifs with hh
    · exact h.half hh
    rw [Nat.mul_div_assoc _ h.dyad.even]
    exact dvd_mul_right _ _
  have hx : alternate Z (i+reservedTime P Z/2) = -alternate Z i := by
    unfold reservedTime
    split_ifs with hh
    · exact h.dyad.flip i
    have hu : Odd P := Nat.not_even_iff_odd.mp (fun ht =>
      hh ((pp_base Nat.prime_two.isPrimePow hp (even_iff_two_dvd.mp ht)).symm.trans
        Nat.prime_two.minFac_eq))
    obtain ⟨j,hj⟩ := hu
    have hw : i+P*Z/2 = i+Z/2+j*Z := by
      rw [hj,Nat.mul_div_assoc _ h.dyad.even,add_mul,one_mul,mul_comm 2 j,
        mul_assoc,Nat.mul_div_cancel' h.dyad.even]
      omega
    rw [hw,cyclic h.dyad.period (dvd_mul_left _ _) _,h.dyad.flip]
  rw [pulse,pulse,pattern,pattern,cyclic (mask_period P) he i,hx,mul_neg,Int.cast_neg]

theorem Edge.p_cycle (h : Edge P n k Z) (hp : IsPrimePow P) (he : P.minFac ≠ 2) (i : ℕ) :
    ∑ j ∈ range P.minFac, pulse P Z (i+reservedTime P Z/P.minFac*j) = 0 := by
  have hh : reservedTime P Z/P.minFac = child P*Z := by
    rw [reservedTime,if_neg he,mul_comm P Z,Nat.mul_div_assoc _ (Nat.minFac_dvd P),
      child,radix,if_neg he,mul_comm]
  have hu (j : ℕ) : pulse P Z (i+reservedTime P Z/P.minFac*j) =
      (tone P.minFac ((i/child P + Z*j)%P.minFac) * alternate Z i : ℤ) := by
    have ht : Z ∣ child P*Z*j := (dvd_mul_left _ _).trans (dvd_mul_right _ _)
    rw [pulse,hh,pattern,maskSign,if_neg he,cyclic h.dyad.period ht i,digit,
      mul_assoc,Nat.add_mul_div_left _ _ (child_pos hp),show radix P = P.minFac by
        rw [radix,if_neg he]]
  have ha := Nat.minFac_prime hp.ne_one
  have hb : P.minFac.Coprime Z := (h.pair hp he).coprime.of_dvd_left (Nat.minFac_dvd P)
  simp only [hu,← Int.cast_sum,← sum_mul,tone_cycle (ha.odd_of_ne_two he) hb,zero_mul,Int.cast_zero]

theorem div_phase (hz : z^t = 1) (he : ¬IsPrimitiveRoot z t) :
    ∃ p, p.Prime ∧ p ∣ t ∧ z^(t/p) = 1 := by
  have hd := orderOf_dvd_iff_pow_eq_one.mpr hz
  have hh : t/orderOf z ≠ 1 := by
    intro h
    have hu := Nat.div_mul_cancel hd
    rw [h,one_mul] at hu
    exact he (hu ▸ IsPrimitiveRoot.orderOf z)
  obtain ⟨p,hp,hpt⟩ := Nat.exists_prime_and_dvd hh
  have ht := hpt.trans (Nat.div_dvd_of_dvd hd)
  refine ⟨p,hp,ht,orderOf_dvd_iff_pow_eq_one.mp ((Nat.dvd_div_iff_mul_dvd ht).mpr ?_)⟩
  rw [mul_comm]
  exact (Nat.dvd_div_iff_mul_dvd hd).mp hpt

end
end XII
