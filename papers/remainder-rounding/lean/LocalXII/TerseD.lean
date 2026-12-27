import LocalXII.CenterD

namespace LocalXII
open Polynomial Finset SignReserve
noncomputable section

namespace Input
variable {n d : ℕ} {mode : Option ℤ} {σ : ℤ} {P Q H K : ℤ[X]} {W : ℝ[X]}

def Short (P Q : ℤ[X]) := ∀ i ≥ P.natDegree, Q.coeff i = 0

def lifted (n : ℕ) (mode : Option ℤ) (Q : ℤ[X]) :=
  blank n mode + mix n (2*Q) mode

theorem short_rem (hp : P.Monic) (Q : ℤ[X]) : Short P (Q %ₘ P) := by
  intro i hi
  by_cases e : P = 1
  · rw [e,modByMonic_one,coeff_zero]
  · exact coeff_eq_zero_of_natDegree_lt ((natDegree_modByMonic_lt _ hp e).trans_le hi)

theorem Short.small (h : Short P Q) : Q.natDegree ≤ P.natDegree :=
  natDegree_le_iff_coeff_eq_zero.mpr fun i hi => h i hi.le

theorem Short.add (h : Short P H) (g : Short P K) : Short P (H+K) :=
  fun i hi => by rw [coeff_add,h i hi,g i hi,add_zero]

theorem residue (hp : P.Monic) (Q : ℤ[X]) : P ∣ Q %ₘ P - Q := by
  rw [modByMonic_eq_sub_mul_div Q hp,sub_right_comm,sub_self,zero_sub]
  exact dvd_neg.mpr (dvd_mul_right _ _)

theorem rem_add (_hp : P.Monic) (Q : ℤ[X]) : (2*Q) %ₘ P = 2*(Q %ₘ P) := by
  rw [two_mul,add_modByMonic Q Q,two_mul]

theorem half_read (hn : 0 < n) (fr : Frame n mode H W) :
    ∃ V : ℤ[X], V.natDegree < extent n mode ∧ H = lifted n mode V := by
  let f := fun i => (H.coeff i - 1)/2
  let v := pack (extent n mode) f
  have fit : v.natDegree < extent n mode := pack_width (extent_pos hn fr.valid) _
  refine ⟨v,fit,?_⟩
  have agree : pack (extent n mode) H.coeff = seed n mode + 2*v := by
    unfold seed v
    rw [pack,pack,pack,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have e : H.coeff i = 1 + 2*f i := by
      have := Int.mul_ediv_cancel' (fr.odd i ((mem_range.mp hi).trans_le (extent_le _ _)))
      unfold f
      omega
    rw [e,map_add,map_one,map_mul,map_ofNat]
    ring
  rw [lifted,blank,← mix_add,← agree,split hn fr.valid fr.fitZ fr.foldZ]

theorem early (hn : 0 < n) (fr : Frame n mode H W)
    (hp : P.Monic) (recip : P ∣ P.reverse) :
    ∃ Q : ℤ[X], Short P Q ∧ P ∣ lifted n mode Q-H := by
  obtain ⟨V,fit,hv⟩ := half_read hn fr
  refine ⟨_,short_rem hp V,?_⟩
  rw [hv,lifted,lifted,add_sub_add_left_eq_sub,mix_two,mix_two,← mul_sub,← mix_sub]
  refine dvd_mul_of_dvd_right (mix_member ?_ recip (residue hp _) mode) _
  exact (natDegree_sub_le _ _).trans_lt
    (max_lt (natDegree_modByMonic_le_left.trans_lt fit) fit) |>.trans_le (extent_le _ _)

theorem lifted_frame (hn : 0 < n) (fr : Frame n mode H W) (fit : Q.natDegree < n) :
    Frame n mode (lifted n mode Q) W := by
  have h : (2*Q).natDegree < n := by
    refine natDegree_mul_le.trans_lt ?_
    rwa [natDegree_ofNat,zero_add]
  have z : (0:ℝ[X]).natDegree < n := by simpa
  have e := (blank_frame hn fr).adjust h ⟨Q,rfl⟩ z
  have eq : mix n (0:ℝ[X]) mode = 0 := by cases mode <;> simp [mix]
  rwa [eq,add_zero] at e

end Input

end
end LocalXII
