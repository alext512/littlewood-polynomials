import SignReserve.Stride

namespace SignReserve
open Finset Polynomial
noncomputable section

variable {L G : ℤ[X]} {d n j t : ℕ}

theorem relation (h : Signed L d) (g : GcdOf L d G) (a t : ℕ) :
    ∑ i ∈ range (d+1), L.coeff i • column G (a+i*(t+1)) = 0 := by
  apply toR_inj
  simp only [toR_sum, toR_smul, toR_zero]
  rw [show (fun i => (L.coeff i : ℝ) • toR (column G (a+i*(t+1)))) =
    fun i => (L.coeff i : ℝ) • realCol (column G) (a+i*(t+1)) from rfl]
  apply (comb_zero g h _ (fun i => a+i*(t+1)) (fun i => (L.coeff i : ℝ))).mpr
  have P : ∑ i ∈ range (d+1), C (L.coeff i : ℝ) * X^(a+i*(t+1)) =
      X^a * expand ℝ (t+1) (lifts ℝ L) := by
    have w : (lifts ℝ L).natDegree < d+1 := by rw [lift_degree,h.degree]; omega
    conv_rhs => rw [← pack_back w, pack, _root_.map_sum,Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    rw [_root_.map_mul, _root_.map_pow,expand_C,expand_X,lift_coeff,pow_add,← pow_mul,
      mul_comm i (t+1)]
    ring
  rw [P]
  apply dvd_mul_of_dvd_right
  unfold lifts
  rw [← map_expand]
  exact Polynomial.map_dvd _ (g.all h (Nat.succ_pos t))

theorem copied (h : Signed L d) (g : GcdOf L d G) (ht : t < count d n) (j : ℕ) :
    ∑ i ∈ active L d n j, weight L d n j i • column G (hit d n j t i) = column G j := by
  let e := edge d n j
  let S := (range (d+1)).erase e
  have main := relation h g (base d n j t) t
  change (∑ i ∈ range (d+1), L.coeff i • column G (hit d n j t i)) = 0 at main
  rw [← Finset.add_sum_erase _ _ (edge_mem d n j),hit_edge ht] at main
  have y : ∑ i ∈ S, L.coeff i • column G (hit d n j t i) =
      -(L.coeff e • column G j) := by
    rw [eq_neg_iff_add_eq_zero,add_comm]
    exact main
  have filt : (∑ i ∈ active L d n j, L.coeff i • column G (hit d n j t i)) =
      ∑ i ∈ S, L.coeff i • column G (hit d n j t i) := by
    rw [active, sum_filter]
    refine sum_congr rfl fun i _ => ?_
    by_cases z : L.coeff i = 0 <;> simp [z]
  unfold weight
  simp only [mul_smul,← Finset.smul_sum,filt,y]
  change (-L.coeff e) • -(L.coeff e • column G j) = _
  rw [neg_smul,smul_neg,neg_neg,smul_smul,(h.endpoint n j).sq,one_smul]

theorem copy_signs (h : Signed L d) (g : GcdOf L d G)
    (ht : t < count d n) (j : ℕ) :
    SignedOn (column G) (sites L d n j t) (column G j) := by
  let f := hit d n j t
  let inv := Function.invFun f
  have left : Function.LeftInverse inv f := Function.leftInverse_invFun (hit_inj d n j t)
  refine ⟨fun x => weight L d n j (inv x),?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,e⟩ := mem_image.mp hx
    dsimp only
    rw [←e,show inv (hit d n j t i) = i from left i]
    exact active_bit h i hi
  · rw [sites,sum_image (hit_inj d n j t).injOn]
    exact (sum_congr rfl (fun i _ => by dsimp only; rw [show inv (hit d n j t i) = i from left i])).trans
      (copied h g ht j)

end
end SignReserve
