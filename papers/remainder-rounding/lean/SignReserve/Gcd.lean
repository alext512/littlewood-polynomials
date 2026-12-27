import SignReserve.Signed

namespace SignReserve
noncomputable section
open Polynomial Finset

variable {L G H : ℤ[X]} {d : ℕ}

theorem Signed.finish (h : Signed L d) (m : G.Monic)
    (div : ∀ i < d+1, G ∣ expand ℤ (i+1) L)
    (c : Comb (lifts ℚ L) d (lifts ℚ G)) : GcdOf L d G := by
  refine ⟨m, div, fun P hi => ?_⟩
  have pl : P ∣ L := by simpa using hi 0 (Nat.succ_pos d)
  obtain ⟨Q,q,lq⟩ := h.orient
  have prim := isPrimitive_of_dvd q.isPrimitive (pl.trans lq)
  apply (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast P G prim m.isPrimitive).mpr
  change lifts ℚ P ∣ lifts ℚ G
  obtain ⟨A,eq⟩ := c
  rw [eq]
  apply Finset.dvd_sum
  intro i hi'
  apply dvd_mul_of_dvd_right
  have hv := Polynomial.map_dvd (algebraMap ℤ ℚ) (hi i (mem_range.mp hi'))
  rw [map_expand] at hv
  exact hv

theorem GcdOf.unique (h : GcdOf L d G) (k : GcdOf L d H) : H = G :=
  eq_of_monic_of_dvd_of_natDegree_le h.monic k.monic
    (k.greatest G h.divides)
    (natDegree_le_of_dvd (h.greatest H k.divides) h.monic.ne_zero)

theorem Signed.gcd (h : Signed L d) : ∃! G, GcdOf L d G := by
  obtain ⟨P,m,div,c⟩ := h.certificate
  have a := h.finish m div c
  exact ⟨P,a,fun _ k => a.unique k⟩

theorem GcdOf.bezout (g : GcdOf L d G) (h : Signed L d)
    (K : Type) [Field K] [CharZero K] : Comb (lifts K L) d (lifts K G) := by
  obtain ⟨P,m,div,c⟩ := h.certificate
  have e := g.unique (h.finish m div c)
  subst P
  obtain ⟨A,eq⟩ := c
  have map_lifts (Q : ℤ[X]) : (lifts ℚ Q).map (Rat.castHom K) = lifts K Q := by
    unfold lifts
    rw [Polynomial.map_map]
    congr 1
    exact Subsingleton.elim _ _
  refine ⟨fun i => (A i).map (Rat.castHom K), ?_⟩
  have eq' := congrArg (Polynomial.map (Rat.castHom K)) eq
  simpa only [map_lifts, Polynomial.map_sum, Polynomial.map_mul, map_expand] using eq'

theorem GcdOf.base (g : GcdOf L d G) : G ∣ L := by
  simpa using g.divides 0 (Nat.succ_pos d)

theorem GcdOf.rank (g : GcdOf L d G) (h : Signed L d) :
    0 < G.natDegree ∧ G.natDegree ≤ d := by
  have dvd : X - C (1:ℤ) ∣ G := by
    apply g.greatest
    intro i _
    rw [dvd_iff_isRoot, IsRoot, expand_eval, one_pow, h.endzero]
  exact ⟨by simpa only [natDegree_X_sub_C] using natDegree_le_of_dvd dvd g.monic.ne_zero,
    (natDegree_le_of_dvd g.base h.ne).trans h.degree.le⟩

theorem GcdOf.nz (g : GcdOf L d G) (h : Signed L d) : G.coeff 0 ≠ 0 := by
  obtain ⟨Q,q⟩ := g.base
  intro z
  have eq := h.constant
  rw [q,coeff_zero_eq_eval_zero,eval_mul,← coeff_zero_eq_eval_zero,z,zero_mul] at eq
  exact zero_ne_one eq

end
end SignReserve
