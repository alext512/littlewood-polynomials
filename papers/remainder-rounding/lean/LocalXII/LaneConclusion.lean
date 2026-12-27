import LocalXII.LaneWord
import LocalXII.Vector
import LocalXII.ColumnsD

namespace LocalXII
open Polynomial Finset SignReserve
noncomputable section

namespace Demo
open scoped Classical

namespace Tracks
open scoped Classical
variable {F : Finset ℕ} {n a t i N : ℕ} {p j k : ℤ} {z : ℤ → ℤ}

open Arithmetic
variable {P : Batch → ℕ}

def lane (i : Fin base.natDegree) (j : ℤ) :=
  (if (i.val:ℤ) = j%2 then 1 else 0) +
  j/2*((if i.val = 2 then 1 else 0) - (if i.val = 0 then 1 else 0))

theorem law (i : Fin base.natDegree) : Lane (lane i) := by
  refine ⟨(if i.val = 2 then 1 else 0) - (if i.val = 0 then 1 else 0),fun j k => ?_⟩
  rw [lane,lane,show (j+2*k)%2=j%2 by omega,show (j+2*k)/2 = j/2+k by omega]
  ring

theorem col_read (i : Fin base.natDegree) (j : ℕ) :
    column base j i = lane i j := by
  have e : j = 2*(j/2)+j%2 := by omega
  conv_lhs => rw [e]
  rw [literal_column _ _ (by omega),lane]
  simp only [show (↑i.val = (j:ℤ)%2) = (i.val = j%2) from propext (by omega),
    show (↑j:ℤ)/2 = (↑(j/2):ℤ) by omega]

theorem achieved (p : Layout P) (f : F ⊆ range height) (sm : F.card ≤ 3)
    (out : Disjoint F (reserve P)) :
    base ∣ Obstruction.polynomial height (word P F) := by
  have eq : (∑ i ∈ range height, word P F i • column base i) = 0 := by
    funext j
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply,smul_eq_mul,col_read]
    exact corrected p f sm out (law _)
  have e := congrArg toR eq
  simp only [toR_sum,toR_smul,toR_zero] at e
  have v := (pref_zero_iff relation_signed correct_gcd (castZ (word P F)) height).mp e
  rw [pack_cast] at v
  exact (Polynomial.map_dvd_map toReal Int.cast_injective base_monic).mp v

theorem complete (p : Layout P) (f : F ⊆ range height) (sm : F.card ≤ 3)
    (out : Disjoint F (reserve P)) :
    let w := word P F
    Obstruction.Signs height w ∧
    (∀ i ∉ reserve P, w i = if i ∈ F then -pattern i else pattern i) ∧
    (∀ z, Lane z → ∑ i ∈ range height, w i * z i = 0) ∧
    base ∣ Obstruction.polynomial height w ∧
    Exactly 2 (Obstruction.polynomial height w) := by
  have div := achieved p f sm out
  exact ⟨signs _ _,fun _ => on_outside P F,fun _ => corrected p f sm out,div,
    example_exact (signs _ _) div⟩

theorem challenge (l : List Batch) (nd : l.Nodup) (all : ∀ i, i ∈ l) :
    ∃ P r, Greedy l P r ∧ Layout P ∧ reserve P ⊆ range height ∧ (reserve P).card = 171864 ∧
    ∀ F ⊆ range height, F.card ≤ 3 → Disjoint F (reserve P) →
      let w := word P F
      Obstruction.Signs height w ∧
      (∀ i ∉ reserve P, w i = if i ∈ F then -pattern i else pattern i) ∧
      base ∣ Obstruction.polynomial height w ∧
      Exactly 2 (Obstruction.polynomial height w) := by
  obtain ⟨P,r,g⟩ := completes l
  have h := g.layout nd all
  refine ⟨P,r,g,h,h.reserved.1,h.reserved.2,?_⟩
  intro F sub sm out
  obtain ⟨sign,wordEq,_,div,ord⟩ := complete h sub sm out
  exact ⟨sign,wordEq,div,ord⟩

end Tracks

end Demo

end
end LocalXII
