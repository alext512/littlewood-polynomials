import SignReserve.Stencil

namespace SignReserve
open Finset Polynomial
noncomputable section

variable {L G : ℤ[X]} {d w q : ℕ}

theorem generator_row (L : ℤ[X]) (a : Option (Fin (d+1))) (Q : ℝ[X])
    (fits : Q.natDegree + d*stepOf a < w) (j : Fin w) :
    ∑ i : Fin w, Q.coeff i.val * (stencil L.coeff d w (a,i) j:ℝ) =
      (Q * expand ℝ (stepOf a) (lifts ℝ L)).coeff j.val := by
  let T := expand ℝ (stepOf a) (lifts ℝ L)
  have size : Q.natDegree < w := by omega
  have eq : Q * T = ∑ i : Fin w, C (Q.coeff i.val) * (X^i.val * T) := by
    conv_lhs => rw [← pack_back size,pack,Finset.sum_mul,← Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl fun _ _ => mul_assoc ..
  change _ = (Q * T).coeff j.val
  rw [eq,finset_sum_coeff]
  apply sum_congr rfl
  intro i _
  rw [coeff_C_mul]
  by_cases close : i.val + d*stepOf a < w
  · have e : lifts ℝ (shiftPoly L d w (a,i)) = X^i.val*T := by
      simp only [shiftPoly,if_pos close,T,lifts,Polynomial.map_mul,Polynomial.map_pow,
        Polynomial.map_X,map_expand]
    rw [←e,lift_coeff,shift_read]
  · rw [coeff_eq_zero_of_natDegree_lt (show Q.natDegree < i.val by omega),zero_mul,zero_mul]

theorem stencil_span (large : W d ≤ w) (h : Signed L d) (g : GcdOf L d G) {F : ℝ[X]}
    (deg : F.natDegree < w) (dv : lifts ℝ G ∣ F) :
    ∃ b : Stencil d w → ℝ, ∀ j : Fin w,
      ∑ i, b i * (stencil L.coeff d w i j:ℝ) = F.coeff j.val := by
  obtain ⟨B,A,e,b,a⟩ := fitted large h g deg dv
  let Q : Option (Fin (d+1)) → ℝ[X] := fun x => x.elim B (fun i => A i)
  have fit (x : Option (Fin (d+1))) : (Q x).natDegree + d*stepOf x < w := by
    cases x with
    | none => simpa [Q,stepOf] using b
    | some i =>
      have t := Nat.mul_le_mul_left d (show i.val+1 ≤ d+1 from i.isLt)
      change (A i.val).natDegree + d*(i.val+1) < w
      unfold W at large
      nlinarith [a i]
  refine ⟨fun x => (Q x.1).coeff x.2.val,fun j => ?_⟩
  rw [Fintype.sum_prod_type]
  simp only [fun x => generator_row L x (Q x) (fit x) j]
  rw [Fintype.sum_option,e,coeff_add,finset_sum_coeff,← Fin.sum_univ_eq_sum_range]
  simp only [Q,Option.elim,stepOf,expand_one]

theorem feasible (large : W d ≤ w) (h : Signed L d) (g : GcdOf L d G)
    (pr : q.Prime) (lo : d < q) (u a : ℕ) {z c : ZV w}
    (eq : gridValue (column G) q u a z = gridValue (column G) q u a c)
    {b : ℕ} (cap : ∀ i, |c i| ≤ (b:ℤ)) :
    ∃ f, stripPoint (stencil L.coeff d w) z b f := by
  let t (i : ℕ) : ℝ := (pad z i:ℝ) - (pad c i:ℝ)
  have zero : ∑ i ∈ range w, t i • realCol (column G) (grid q u a i) = 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    have e := congrArg toR eq
    simp only [gridValue,toR_sum,toR_smul] at e
    simp only [t,pad,dif_pos (Fin.isLt _),realCol,sub_smul,sum_sub_distrib,e,sub_self]
  obtain ⟨f,ef⟩ := stencil_span large h g (pack_width ((W_pos d).trans_le large) t)
    ((grid_kernel g h pr lo u a _ _).mp zero)
  refine ⟨f,fun j => ?_⟩
  rw [ef,pack_coeff _ j.isLt]
  simp only [t,pad,dif_pos j.isLt,sub_sub_cancel]
  exact_mod_cast cap j

end
end SignReserve
