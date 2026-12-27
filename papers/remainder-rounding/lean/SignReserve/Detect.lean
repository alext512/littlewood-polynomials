import SignReserve.MonicProgram

namespace SignReserve
open Finset Polynomial
noncomputable section

variable {L G : ℤ[X]} {d t q w : ℕ}

theorem point_read (x : ℕ → ℝ) (fit : t < w) :
    ∑ j : Fin w, (unitAt w t j:ℝ) * x j = x t := by
  rw [sum_eq_single (⟨t,fit⟩ : Fin w)]
  · simp [unitAt]
  · intro j _ ne
    rw [unitAt_cast,if_neg (fun e => ne (Fin.ext e.symm)),zero_mul]
  · simp

theorem annihilates (h : Signed L d) (g : GcdOf L d G) (pr : q.Prime)
    (lo : d < q) (i : Stencil d w) (k : Fin G.natDegree) :
    ∑ j : Fin w, (stencil L.coeff d w i j:ℝ) * (column G j k:ℝ) = 0 := by
  have eq := congrFun (shift_zero h g pr lo 0 0 i) k
  simp only [gridValue,grid,Nat.zero_add,pow_zero,mul_one,sum_apply,Pi.smul_apply,
    smul_eq_mul,Pi.zero_apply] at eq
  exact_mod_cast eq

/-- The extra coordinates in any solution represent V_t on the preceding t
columns. The test only uses the signed expansion coefficients. -/
theorem design_value (h : Signed L d) (g : GcdOf L d G) (pr : q.Prime)
    (lo : d < q) (le : t ≤ G.natDegree) {z : Candidate d t → ℝ}
    (ok : Mixed ∅ (design L.coeff d t) (unitAt (W d) t) z)
    (k : Fin G.natDegree) :
    (column G t k : ℝ) = ∑ i : Fin t, z (.inr i) * (column G i k : ℝ) := by
  let x (j : ℕ) := (column G j k:ℝ)
  have fit := le.trans_lt (rank_fits h g)
  calc
    _ = ∑ j : Fin (W d), productRow (design L.coeff d t) z j * x j := by
      simp only [ok.2]
      exact (point_read x fit).symm
    _ = ∑ i, z i * (∑ j, (design L.coeff d t i j : ℝ) * x j) := by
      simp only [productRow,Finset.sum_mul,Finset.mul_sum,mul_assoc]
      rw [sum_comm]
    _ = _ := by
      rw [Fintype.sum_sum_type]
      have hv (i : Stencil d (W d)) :
          ∑ j : Fin (W d), (stencil L.coeff d (W d) i j:ℝ) * x j = 0 :=
        annihilates h g pr lo i k
      have at_i (i : Fin t) :
          ∑ j : Fin (W d), (unitAt (W d) i.val j:ℝ) * x j = x i.val :=
        point_read x (i.isLt.trans fit)
      simp only [design,hv,mul_zero,sum_const_zero,zero_add,at_i]
      rfl

theorem design_lower (h : Signed L d) (g : GcdOf L d G) (pr : q.Prime) (lo : d < q)
    (ok : ∃ z, Mixed ∅ (design L.coeff d t) (unitAt (W d) t) z) : G.natDegree ≤ t := by
  by_contra! lt
  obtain ⟨z,hz⟩ := ok
  have e := design_value h g pr lo lt.le hz ⟨t,lt⟩
  have zero (i : Fin t) : column G i ⟨t,lt⟩ = 0 :=
    (init_col g (i.isLt.trans lt) _).trans (if_neg i.isLt.ne)
  simp only [zero,init_col g lt,ite_true,Int.cast_one,Int.cast_zero,mul_zero,sum_const_zero] at e
  exact one_ne_zero e

theorem design_low (h : Signed L d) (g : GcdOf L d G) (pr : q.Prime) (lo : d < q)
    {z : Candidate d G.natDegree → ℝ}
    (ok : Mixed ∅ (design L.coeff d G.natDegree) (unitAt (W d) G.natDegree) z)
    (k : Fin G.natDegree) :
    z (.inr k) = -(G.coeff k.val:ℝ) := by
  have e := design_value h g pr lo le_rfl ok k
  have v : column G G.natDegree = -(fun i : Fin G.natDegree => G.coeff i.val) := by
    have r := recurrence g h 0
    rw [← Fin.sum_univ_eq_sum_range] at r
    simp only [zero_add] at r
    exact r.trans (congrArg Neg.neg (basis_start g (fun i => G.coeff i.val)))
  simpa [v,init_col g (Fin.isLt _),← Fin.ext_iff] using e.symm

end
end SignReserve
