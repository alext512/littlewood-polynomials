import Sw.Reach

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Grid31 Sieve Reflection
set_option exponentiation.threshold 6000000

variable {h n i s ρ r : ℕ} {σ : ℤ} {z f : Word} {a b : Bool}

def score (h r : ℕ) (b : Bool) :=
  if b then if r%2=1 then antiRate h else palRate h else anyRate h

def freeScore (h : ℕ) := max (antiRate h) (palRate h)

theorem need_block (q : 0 < s) (st : s < 31) (l : ρ < 29791)
    (u : h ≤ 22) (sg : Signs (h*large) f) (order : Vanishes (h*large) (wide_order s ρ) f)
    (law : σ=0 ∨ Signed (h*large) σ f) :
    Grid31.Possible (width h) (cap h) s σ := by
  have a := bounded_product (show h ≤ 23 by omega)
  obtain ⟨z,t⟩ := thirty_one q st l (cap_length a (near_floor (by omega)).1) sg order
  have p := residue_product large_window h
  have hv := (residue_shape h).2.2.2
  obtain ⟨e,j⟩ := piece_wins t st sg a p (j:=14895) (by decide)
    (v:=offset h) (by omega) (w:=width h) (fun _ hi => turn_parity h hi)
  exact ⟨_,⟨e.pos,e.low,law.imp_right (opposite_rows p t)⟩,j⟩

theorem score_law (x : GridLine h) (r : ℕ) (b : Bool) :
    Rating (width h) (cap h) (if b then (-1:ℤ)^r else 0) (score h r b) := by
  cases b
  · exact x.ordinary
  simp only [score,if_true]
  by_cases e : r%2=1
  · rw [if_pos e,show (-1:ℤ)^r = -1 from (Nat.odd_iff.mpr e).neg_one_pow]
    exact x.negative
  rw [if_neg e,show (-1:ℤ)^r = 1 from (Nat.even_iff.mpr (by omega : r%2=0)).neg_one_pow]
  exact x.positive

theorem face_case (n r : ℕ) (g : b = true → Prescribed n r f) :
    (if b then (-1:ℤ)^r else 0)=0 ∨ Signed n (if b then (-1:ℤ)^r else 0) f := by
  by_cases u : b=true
  · rw [if_pos u]
    exact .inr (g u)
  exact .inl (if_neg u)

theorem wins_case (r : ℕ) (g : Wins (width h) (cap h) s (if b then (-1:ℤ)^r else 0) z)
    (u : b = true) : Wins (width h) (cap h) s ((-1:ℤ)^r) z := by
  rwa [if_pos u] at g

theorem feasible (hp : 0 < h) (q : 0 < s) (st : s < 31) (l : ρ < 29791)
    (x : GridLine h) (e : s ≤ score h (wide_order s ρ) b) :
    Reflection.Possible (wide_order s ρ) true b (h*large) := by
  obtain ⟨z,v⟩ := (score_law x _ _ _ q (by omega)).mpr e
  have g := Design.of_row v hp q st l
  have n := positive_length hp
  by_cases u : b = true
  · have t := repeat_flip (wins_case _ v u) (pow_ne_zero _ (by decide)) n.2.2
      (residue_product large_window h)
    obtain ⟨f,sg,ord,_,fp⟩ := g.mirror t
    exact ⟨n.2.1,f,sg,ord.1,fun _ => ord.2,fun _ => fp⟩
  obtain ⟨f,sg,ord,_⟩ := g.word
  exact ⟨n.2.1,f,sg,ord.1,fun _ => ord.2,fun y => (u y).elim⟩

theorem by_score (hp : 0 < h) (q : 0 < s) (st : s < 31) (l : ρ < 29791)
    (x : GridLine h) :
    Reflection.Possible (wide_order s ρ) a b (h*large) ↔ s ≤ score h (wide_order s ρ) b := by
  constructor
  · rintro ⟨_,f,sg,ord,_,fp⟩
    by_cases small : h ≤ 22
    · apply (score_law x _ _ _ q (by omega)).mp
      exact need_block q st l small sg ord (face_case _ _ fp)
    simp only [score,anyRate,antiRate,palRate,if_neg small]
    split_ifs <;> omega
  · intro e
    have hit := feasible hp q st l x e
    cases a
    · exact hit.weaken
    exact hit

theorem free_needed (q : 0 < s) (st : s < 31) (l : ρ < 29791)
    (x : GridLine h) (e : Flexible (wide_order s ρ) (h*large)) : s ≤ freeScore h := by
  by_cases small : h ≤ 22
  · obtain ⟨_,f,sg,ord,v⟩ := e
    rcases v with v|v
    · exact le_max_of_le_right ((x.positive _ q (by omega)).mp
        (need_block q st l small sg ord (.inr v)))
    exact le_max_of_le_left ((x.negative _ q (by omega)).mp
      (need_block q st l small sg ord (.inr v)))
  simp only [freeScore,antiRate,palRate,if_neg small,max_self]
  omega

end
end Shortest.Frequency
