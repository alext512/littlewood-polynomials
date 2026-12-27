import LocalXII.Slide
import SignReserve.Copies
import SignReserve.Parity

namespace LocalXII
open Polynomial Finset SignReserve
noncomputable section

variable {d n : ℕ} {L G : ℤ[X]}

theorem slideZ_add (h : Signed L d) (g : GcdOf L d G) (a b : ℕ) (x : Lat G) :
    slideZ G (a+b) x = slideZ G a (slideZ G b x) := by
  apply toR_inj
  simp only [slideZ,← action_cast]
  exact slide_add h g a b _

theorem unit_back (h : Signed L d) (g : GcdOf L d G) :
    ∀ i, ∃ z, slideZ G 1 z = column G i := by
  rintro (_|i)
  · refine ⟨∑ j ∈ range d, (-L.coeff (j+1)) • column G j,?_⟩
    rw [slide_sumZ]
    have rel := relation h g 0 0
    rw [sum_range_succ'] at rel
    simp only [zero_add,mul_one,h.constant,one_smul] at rel
    simp only [slide_smulZ,slide_col h g]
    simp only [neg_smul,sum_neg_distrib,Nat.add_comm 1]
    exact (neg_eq_of_add_eq_zero_right rel)
  · exact ⟨column G i,(slide_col h g _ _).trans (congrArg (column G) (by omega))⟩

theorem back_unit (h : Signed L d) (g : GcdOf L d G) :
    Function.Surjective (slideZ G 1) := by
  intro x
  choose z hz using unit_back h g
  refine ⟨∑ i : Fin G.natDegree, x i • z i.val,?_⟩
  rw [slide_sumZ]
  simp only [slide_smulZ,hz]
  exact basis_start g x

theorem back (h : Signed L d) (g : GcdOf L d G) (a : ℕ) :
    Function.Surjective (slideZ G a) := by
  induction a with
  | zero =>
    intro x
    exact ⟨x,by simpa only [slideZ,actionZ,zero_add] using basis_start g x⟩
  | succ a ih =>
    intro x
    obtain ⟨y,hy⟩ := ih x
    obtain ⟨z,hz⟩ := back_unit h g y
    exact ⟨z,by rw [slideZ_add h g,hz,hy]⟩

/-- Even lattice shifts measured in global real coordinates. -/
def Twice (G : ℤ[X]) (x : Vec G) : Prop := ∃ z, x = (2:ℝ) • toR (r:=G.natDegree) z

variable {x y : Vec G}

theorem Twice.sub (a : Twice G x) (b : Twice G y) : Twice G (x-y) := by
  obtain ⟨v,rfl⟩ := a
  obtain ⟨w,rfl⟩ := b
  exact ⟨v-w,by rw [toR_sub,smul_sub]⟩

theorem Twice.add (a : Twice G x) (b : Twice G y) : Twice G (x+y) := by
  obtain ⟨v,rfl⟩ := a
  obtain ⟨w,rfl⟩ := b
  exact ⟨v+w,by rw [toR_add,smul_add]⟩

theorem Twice.slide (h : Signed L d) (g : GcdOf L d G) {a : ℕ}
    (b : Twice G (slide G a x)) : Twice G x := by
  obtain ⟨v,hv⟩ := b
  obtain ⟨w,rfl⟩ := back h g a v
  exact ⟨w,slide_left h g a (by simp only [hv,map_smul,LocalXII.slide,slideZ,action_cast])⟩

def OddCut (G : ℤ[X]) (b : ℕ) (x : Vec G) : Prop := Twice G (x-center G b)

theorem odd_segment (h : Signed L d) (g : GcdOf L d G) {a m : ℕ}
    (left : OddCut G a x) (right : OddCut G (a+m) y) :
    ∃ z, OddOn (column G) m z ∧ slide G a (toR z) = y-x := by
  obtain ⟨u,hu⟩ := Twice.sub right left
  obtain ⟨v,rfl⟩ := back h g a u
  let c := ∑ i ∈ range m, column G i
  have hc : toR c = center G m := toR_sum _ _
  refine ⟨c + (2:ℤ) • v,?_,?_⟩
  · intro j
    refine ⟨v j,?_⟩
    simp [c,sum_apply]
  · rw [slide_center h g] at hu
    rw [toR_add,toR_smul,hc,map_add,map_smul]
    push_cast
    rw [show slide G a (toR v) = toR (slideZ G a v) from action_cast _ _ _,← hu]
    abel

end
end LocalXII
