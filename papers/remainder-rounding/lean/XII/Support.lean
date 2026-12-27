import XII.Pulse

/-! The reference word has only primitive order-t frequencies, with exact finite orthogonality. -/
namespace XII
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

variable {P Z p n k t : ℕ} {u : ℕ → ℂ} {z : ℂ}

theorem kill_cycle (hp : 0 < p) (hu : Function.Periodic u t) (hz : z^t = 1)
    (he : z^(t/p) = 1) (hh : ∀ i, ∑ j ∈ range p, u (i+t/p*j) = 0) :
    testAt t u z = 0 := by
  let a := fun i => u i * z^i
  have ha : Function.Periodic a t := hu.mul (cycles_pow hz)
  have hc (i j : ℕ) : a (i+t/p*j) = u (i+t/p*j) * z^i := by
    simp only [a,pow_add,pow_mul,he,one_pow,mul_one]
  have hw (j : ℕ) : ∑ i ∈ range t, a (i+t/p*j) = testAt t u z := cycle_shift ha _
  have hx : ∑ _j ∈ range p, testAt t u z = 0 := by
    rw [← sum_congr (s₁:=range p) rfl (fun j _ => hw j),sum_comm]
    exact sum_eq_zero fun i _ => by simp only [hc,← sum_mul,hh,zero_mul]
  rw [sum_const,card_range,nsmul_eq_mul] at hx
  exact (mul_eq_zero.mp hx).resolve_left (by exact_mod_cast hp.ne')

theorem Dyad.prime_dvd (h : Dyad Z) (hp : p.Prime) (hd : p ∣ Z) : p = 2 := by
  obtain ⟨i,rfl⟩ := h
  exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hd)

theorem Edge.prime_dvd (h : Edge P n k Z) (hp : IsPrimePow P) (hc : p.Prime)
    (hd : p ∣ reservedTime P Z) : p = 2 ∨ p = P.minFac ∧ P.minFac ≠ 2 := by
  unfold reservedTime at hd
  split_ifs at hd with he
  · exact Or.inl (h.dyad.prime_dvd hc hd)
  rcases hc.dvd_mul.mp hd with hd|hd
  · exact Or.inr ⟨hc.minFac_eq.symm.trans (pp_base hc.isPrimePow hp hd),he⟩
  exact Or.inl (h.dyad.prime_dvd hc hd)

theorem Edge.support (h : Edge P n k Z) (hp : IsPrimePow P) :
    Spectral (reservedTime P Z) (pulse P Z) := by
  refine ⟨h.pos hp,h.periodic,fun z hz hu => ?_⟩
  obtain ⟨p,hp',hd,he⟩ := div_phase hz hu
  refine kill_cycle hp'.pos h.periodic hz he ?_
  rcases h.prime_dvd hp hp' hd with rfl|⟨rfl,hh⟩
  · intro i
    rw [Finset.sum_range_succ,Finset.sum_range_one,mul_zero,add_zero,mul_one,h.half_flip hp]
    exact add_neg_cancel _
  exact h.p_cycle hp hh

theorem Edge.projection (h : Edge P n k Z) {Q r L : ℕ} (hc : Companion P Q r n k L (reservedTime P Z))
    (hz : z^(P*Q) = 1) : testAt n (pulse P Z) z = 0 :=
  (h.support hc.left).orthogonal hc.period hc.s_dvd (cycles_pow hz) hc.off

end
end XII
