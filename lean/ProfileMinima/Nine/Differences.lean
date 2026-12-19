import Nine.Rows

namespace Nine
open Finset

/-! Projection from modulus nine to modulus three. -/

def proj (x : Vec) : Triple := ![x 0+x 3+x 6,x 1+x 4+x 7,x 2+x 5+x 8]
def Flat (x : Vec) : Prop := proj x = 0
def sum3 (x : Triple) := x 0 + x 1 + x 2

theorem proj_diff (x : Vec) : proj (diff x) = diff (proj x) := by
  funext i
  fin_cases i <;> simp [proj,diff] <;> ring

theorem proj_delta (k : ℕ) (x : Vec) : proj (delta k x) = delta k (proj x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [delta,proj_diff,ih,delta]

theorem proj_sub (x y : Vec) : proj (x-y) = proj x - proj y := by
  funext i
  fin_cases i <;> simp [proj] <;> ring

theorem proj_sum (x y : Vec) : proj (x+y) = proj x + proj y := by
  funext i
  fin_cases i <;> simp [proj] <;> ring

theorem proj_smul (t : ℤ) (x : Vec) : proj (t • x) = t • proj x := by
  funext i
  fin_cases i <;> simp [proj] <;> ring

theorem proj_neg (x : Vec) : proj (-x) = -proj x := by simpa using proj_smul (-1) x

theorem flat_iff (x : Vec) :
    Flat x ↔ x 0+x 3+x 6 = 0 ∧ x 1+x 4+x 7 = 0 ∧ x 2+x 5+x 8 = 0 := by
  constructor
  · intro h
    exact ⟨congrFun h 0,congrFun h 1,congrFun h 2⟩
  · rintro ⟨a,b,c⟩
    funext j
    fin_cases j <;> assumption

theorem Flat.delta {x : Vec} (h : Flat x) (a : ℕ) : Flat (Nine.delta a x) := by
  unfold Flat at *
  rw [proj_delta,h]
  simpa using delta_smul a 0 (0:Triple)

theorem sum3_diff (x : Triple) : sum3 (diff x) = 0 := by
  simp [sum3,diff]

theorem diff_inj (x : Triple) (z : sum3 x = 0) (h : diff x = 0) : x = 0 := by
  have a : x 0 - x 1 = 0 := congrFun h 1
  have b : x 1 - x 2 = 0 := congrFun h 2
  unfold sum3 at z
  funext i
  fin_cases i <;> simp <;> omega

theorem inject (x : Triple) (z : sum3 x = 0) (d : ℕ) (h : delta d x = 0) : x = 0 := by
  induction d generalizing x with
  | zero => exact h
  | succ d ih =>
    rw [delta_succ] at h
    exact diff_inj x z (ih (diff x) (sum3_diff x) h)

def integral (x : Vec) : Vec :=
  ![0,-x 1,-x 1-x 2,-x 1-x 2-x 3,-x 1-x 2-x 3-x 4,
    -x 1-x 2-x 3-x 4-x 5,x 7+x 8,x 8,0] + ![0,0,0,0,0,0,x 0,x 0,x 0]

theorem antidifference {x : Vec} (h : Flat x) : diff (integral x) = x := by
  obtain ⟨a,b,c⟩ := (flat_iff x).mp h
  funext i
  fin_cases i <;> simp [diff,integral]
  omega

theorem flat_power {x : Vec} (h : Flat x) (k : ℕ) :
    Cyclic (k+1) x ↔ ∃ z, Flat z ∧ delta k z = x := by
  constructor
  · rintro ⟨y,e⟩
    rw [delta_succ] at e
    refine ⟨diff y,?_,e⟩
    apply inject _ (by rw [proj_diff,sum3_diff]) k
    rw [← proj_delta,e]
    exact h
  · rintro ⟨z,hz,rfl⟩
    exact ⟨integral z,by rw [delta_succ,antidifference hz]⟩

end Nine
