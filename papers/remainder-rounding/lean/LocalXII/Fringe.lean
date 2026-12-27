import LocalXII.Back
import LocalXII.Mirror
import Mathlib.Data.Real.Archimedean

namespace LocalXII
open Polynomial Finset SignReserve
noncomputable section

variable {d n b : ℕ} {L G : ℤ[X]} {x y : Vec G}

def Fringe (G : ℤ[X]) (n b : ℕ) (x : Vec G) : Prop :=
  ∃ (j : Fin G.natDegree → ℕ) (e : Vec G),
    (∀ i, j i < n ∧ b ≤ j i + G.natDegree ∧ j i < b+G.natDegree ∧ |e i| ≤ 1) ∧
    ∑ i, e i • vec G (j i) = x

def Border (G : ℤ[X]) (n b : ℕ) (x : Vec G) : Prop :=
  ∃ y z, Fringe G n b y ∧ Fringe G n b z ∧ x = y+z

theorem Fringe.neg (p : Fringe G n b x) : Fringe G n b (-x) := by
  obtain ⟨j,e,h,rfl⟩ := p
  refine ⟨j,-e,fun i => ?_,by simp only [Pi.neg_apply,neg_smul,sum_neg_distrib]⟩
  simpa only [Pi.neg_apply,abs_neg] using h i

theorem Fringe.double (p : Fringe G n b x) : Border G n b x := by
  obtain ⟨j,e,h,rfl⟩ := p
  refine ⟨_,0,⟨j,e,h,rfl⟩,⟨j,0,fun i => ?_,by simp⟩,(add_zero _).symm⟩
  exact ⟨(h i).1,(h i).2.1,(h i).2.2.1,by simp⟩

theorem zero_border (size : G.natDegree ≤ n) (hb : b ≤ n) : Border G n b 0 := by
  apply Fringe.double
  refine ⟨fun i => b-G.natDegree+i.val,0,fun i => ?_,by simp⟩
  have := i.isLt
  simp only [Pi.zero_apply,abs_zero]
  exact ⟨by omega,by omega,by omega,zero_le_one⟩

theorem Border.neg (p : Border G n b x) : Border G n b (-x) := by
  obtain ⟨y,z,h,k,rfl⟩ := p
  exact ⟨_,_,h.neg,k.neg,by abel⟩

theorem Fringe.turn (h : Signed L d) (g : GcdOf L d G) (size : G.natDegree ≤ n)
    (mid : b+b=n) (p : Fringe G n b x) {σ : ℝ} (unit : |σ| = 1) :
    Fringe G n b (σ • mirror G n x) := by
  obtain ⟨j,e,k,rfl⟩ := p
  refine ⟨fun i => n-1-j i,σ • e,fun i => ?_,?_⟩
  · obtain ⟨lt,lo,hi,cap⟩ := k i
    dsimp only
    refine ⟨by omega,by omega,by omega,?_⟩
    rwa [Pi.smul_apply, smul_eq_mul,abs_mul,unit,one_mul]
  · rw [map_sum,smul_sum]
    exact sum_congr rfl fun i _ => by
      rw [Pi.smul_apply, smul_eq_mul,mul_smul,map_smul,mirror_vec h g size (k i).1]

def unshift (G : ℤ[X]) (a : ℕ) := Function.invFun (slide G a)

theorem unshift_view (h : Signed L d) (g : GcdOf L d G) (a : ℕ) (x : Vec G) :
    slide G a (unshift G a x) = x :=
  Function.rightInverse_invFun (slide_onto h g a) _

def snapped (G : ℤ[X]) (b : ℕ) (x : Vec G) : Lat G :=
  slideZ G (b-G.natDegree) (fun i => ⌊unshift G (b-G.natDegree) x i+1/2⌋)

theorem snapped_close (h : Signed L d) (g : GcdOf L d G) (le : G.natDegree ≤ b)
    (bn : b ≤ n) (x : Vec G) :
    Fringe G n b ((2:ℝ) • (toR (snapped G b x)-x)) := by
  let a := b-G.natDegree
  let y := unshift G a x
  let z : Lat G := fun i => ⌊y i+1/2⌋
  let e := (2:ℝ) • (toR z-y)
  refine ⟨fun i => a+i.val,e,fun i => ?_,?_⟩
  · have := i.isLt
    dsimp only
    refine ⟨by unfold a; omega,by unfold a; omega,by unfold a; omega,?_⟩
    simp only [e,z,toR, Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
    exact abs_le.mpr ⟨by linarith [Int.lt_floor_add_one (y i+1/2)],
      by linarith [Int.floor_le (y i+1/2)]⟩
  · change slide G a e = (2:ℝ) • (toR (slideZ G a z) - x)
    unfold e
    rw [map_smul,map_sub,show slide G a (toR z) = toR (slideZ G a z) from action_cast _ _ _,
      unshift_view h g]

end
end LocalXII
