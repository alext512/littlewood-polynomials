import LocalXII.Vector

namespace LocalXII
open Polynomial Finset SignReserve
noncomputable section

variable {d n : ℕ} {L G : ℤ[X]}

abbrev slide (G : ℤ[X]) (a : ℕ) := action G (fun i => a+i)
abbrev slideZ (G : ℤ[X]) (a : ℕ) := actionZ G (fun i => a+i)

theorem slide_vec (h : Signed L d) (g : GcdOf L d G) (a i : ℕ) :
    slide G a (vec G i) = vec G (a+i) := by
  apply action_value g (n:=G.natDegree+i+1) (by omega) _ (by omega)
  intro c zero
  rw [comb_zero g h]
  have dvd := dvd_mul_of_dvd_right ((pref_zero_iff h g c _).mp zero) (X^a : ℝ[X])
  simpa only [pack,mul_sum,← pow_add,mul_left_comm (X^a) (C _)] using dvd

theorem slide_col (h : Signed L d) (g : GcdOf L d G) (a i : ℕ) :
    slideZ G a (column G i) = column G (a+i) := by
  apply toR_inj
  rw [slideZ,← action_cast]
  exact slide_vec h g a i

theorem slide_left (h : Signed L d) (g : GcdOf L d G) (a : ℕ) :
    Function.Injective (slide G a) := by
  have zero (x : Vec G) (hx : slide G a x = 0) : x = 0 := by
    change ∑ i : Fin G.natDegree, x i • vec G (a+i.val) = 0 at hx
    rw [comb_zero g h] at hx
    have e : ∑ i : Fin G.natDegree, C (x i) * X^(a+i.val) =
        X^a * ∑ i : Fin G.natDegree, C (x i) * X^i.val := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by rw [pow_add,mul_left_comm]
    have nz : (SignReserve.lifts ℝ G).coeff 0 ≠ 0 := by
      rw [lift_coeff]
      exact_mod_cast g.nz h
    rw [e, drop_shift nz] at hx
    exact (vec_start g x).symm.trans ((comb_zero g h univ Fin.val x).mpr hx)
  intro x y he
  exact sub_eq_zero.mp (zero (x-y) (by rw [map_sub,he,sub_self]))

theorem slide_onto (h : Signed L d) (g : GcdOf L d G) (a : ℕ) :
    Function.Surjective (slide G a) :=
  LinearMap.injective_iff_surjective.mp (slide_left h g a)

theorem slide_sumZ (G : ℤ[X]) (a : ℕ) {ι : Type} (s : Finset ι) (f : ι → Lat G) :
    slideZ G a (∑ i ∈ s, f i) = ∑ i ∈ s, slideZ G a (f i) := by
  apply toR_inj
  simp only [slideZ, toR_sum,← action_cast,map_sum]

theorem slide_smulZ (G : ℤ[X]) (a : ℕ) (c : ℤ) (x : Lat G) :
    slideZ G a (c • x) = c • slideZ G a x := by
  apply toR_inj
  simp only [slideZ,toR_smul,← action_cast,map_smul]

theorem slide_add (h : Signed L d) (g : GcdOf L d G) (a b : ℕ) (x : Vec G) :
    slide G (a+b) x = slide G a (slide G b x) := by
  change (∑ i : Fin G.natDegree, x i • vec G (a+b+i.val)) = slide G a (∑ i : Fin G.natDegree, x i • vec G (b+i.val))
  rw [map_sum]
  exact sum_congr rfl fun i _ => by rw [map_smul,slide_vec h g,add_assoc]

theorem slide_seg (h : Signed L d) (g : GcdOf L d G) (a m : ℕ) (f : ℕ → ℝ) :
    slide G a (pref G (fun i => f (a+i)) m) = seg G a m f := by
  simp only [pref,map_sum,map_smul,slide_vec h g,seg]

theorem slide_center (h : Signed L d) (g : GcdOf L d G) (a m : ℕ) :
    center G (a+m) = center G a + slide G a (center G m) := by
  simp only [center,sum_range_add,map_sum,slide_vec h g]

end
end LocalXII
