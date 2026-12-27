import SignReserve.Roots

namespace SignReserve
noncomputable section
open Polynomial Finset

variable {K : Type} [Field K] [CharZero K] {L G : ℤ[X]} {d q s : ℕ}

theorem GcdOf.sub (g : GcdOf L d G) (K : Type) [Field K]
    (i : ℕ) (hi : i < d+1) : lifts K G ∣ expand K (i+1) (lifts K L) := by
  unfold lifts
  rw [← map_expand]
  exact Polynomial.map_dvd _ (g.divides i hi)

theorem GcdOf.root (g : GcdOf L d G) (h : Signed L d)
    {z : K} (hz : (lifts K G).IsRoot z) :
    z ≠ 0 ∧ 0 < orderOf z ∧ orderOf z ≤ d := by
  have ne : z ≠ 0 := by
    intro e
    have root := hz.dvd (g.sub K 0 (Nat.succ_pos d))
    rw [IsRoot,e,expand_eval,zero_add,pow_one,← coeff_zero_eq_eval_zero,
      lifts,coeff_map,h.constant,map_one] at root
    exact one_ne_zero root
  have degree : (lifts K L).natDegree = d :=
    (natDegree_map_eq_of_injective (f:=algebraMap ℤ K) (Int.cast_injective (α:=K)) _).trans h.degree
  refine ⟨ne,power_order (lifts_ne K h.ne) degree ne ?_⟩
  intro i hi
  rw [IsRoot,← expand_eval]
  exact hz.dvd (g.sub K i hi)

theorem GcdOf.all_closed [IsAlgClosed K] (g : GcdOf L d G) (h : Signed L d)
    (hs : 0 < s) : lifts K G ∣ expand K s (lifts K L) := by
  have nz := lifts_ne K h.ne
  apply dvd_from_mult (lifts_ne K g.monic.ne_zero) ((expand_ne_zero hs).mpr nz)
  intro z hz
  obtain ⟨ne,pos,le⟩ := g.root h hz
  let i := (s-1) % orderOf z
  have hi : i < d+1 := Nat.lt_succ_of_le ((Nat.mod_lt _ pos).le.trans le)
  have he : z ^ (i+1) = z ^ s := by
    rw [pow_succ, show z^i = z^(s-1) from pow_mod_orderOf _ _, ← pow_succ,
      Nat.sub_add_cancel hs]
  have low := mult_of_dvd ((expand_ne_zero (Nat.succ_pos i)).mpr nz) (g.sub K i hi) z
  rw [expand_mult ne (Nat.succ_pos i) nz, he] at low
  rw [expand_mult ne hs nz]
  exact low

/-- Every positive dilation, derived from the first d+1 only. -/
theorem GcdOf.all (g : GcdOf L d G) (h : Signed L d)
    (hs : 0 < s) : G ∣ expand ℤ s L := by
  let E := AlgebraicClosure ℚ
  rw [← map_dvd_map (algebraMap ℤ E) (Int.cast_injective (α:=E)) g.monic,map_expand]
  exact g.all_closed h hs

theorem GcdOf.stable (g : GcdOf L d G) (h : Signed L d) (K : Type) [Field K] [CharZero K]
    (hs : 0 < s) : lifts K G ∣ expand K s (lifts K G) := by
  obtain ⟨A,eq⟩ := g.bezout h K
  conv_rhs => rw [eq,_root_.map_sum]
  apply Finset.dvd_sum
  intro i _
  rw [_root_.map_mul,expand_expand]
  apply dvd_mul_of_dvd_right
  unfold lifts
  rw [← map_expand]
  exact Polynomial.map_dvd _ (g.all h (Nat.mul_pos hs (Nat.succ_pos _)))

theorem GcdOf.invert_closed [IsAlgClosed K] (g : GcdOf L d G) (h : Signed L d)
    (hq : q.Prime) (big : d < q) (u : ℕ) {P : K[X]}
    (dv : lifts K G ∣ expand K (q^u) P) : lifts K G ∣ P := by
  by_cases pn : P = 0
  · rw [pn]; exact dvd_zero _
  apply dvd_from_mult (lifts_ne K g.monic.ne_zero) pn
  intro z hz
  obtain ⟨ne,pos,le⟩ := g.root h hz
  have cp := hq.coprime_iff_not_dvd.mpr (fun dvd => not_le.mpr (le.trans_lt big) (Nat.le_of_dvd pos dvd))
  obtain ⟨b,hb⟩ := exists_pow_eq_self_of_coprime (cp.pow_left u)
  have hb' : ∃ t : ℕ, 0 < t ∧ z^(t*q^u) = z := by
    by_cases zero : b = 0
    · rw [zero,pow_zero] at hb
      exact ⟨1,by omega,by rw [←hb,one_pow]⟩
    exact ⟨b,by omega,by rw [mul_comm,pow_mul,hb]⟩
  obtain ⟨t,pt,eq⟩ := hb'
  have cmp := (g.stable h K pt).trans ((expand K t).toRingHom.map_dvd dv)
  change lifts K G ∣ expand K t (expand K (q^u) P) at cmp
  rw [expand_expand] at cmp
  have positive := Nat.mul_pos pt (pow_pos hq.pos u)
  have bound := mult_of_dvd ((expand_ne_zero positive).mpr pn) cmp z
  rwa [expand_mult ne positive pn,eq] at bound

theorem GcdOf.invert (g : GcdOf L d G) (h : Signed L d)
    (hq : q.Prime) (big : d < q) (u : ℕ) {P : ℝ[X]}
    (dv : lifts ℝ G ∣ expand ℝ (q^u) P) : lifts ℝ G ∣ P := by
  let E := AlgebraicClosure ℝ
  let f := algebraMap ℝ E
  have compat : (lifts ℝ G).map f = lifts E G := by
    unfold lifts
    rw [Polynomial.map_map]
    congr 1
  have m : (lifts ℝ G).Monic := g.monic.map _
  rw [← map_dvd_map f f.injective m,compat]
  apply g.invert_closed h hq big u
  rw [← compat,← map_expand]
  exact Polynomial.map_dvd _ dv

end
end SignReserve
