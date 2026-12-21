import Reflection.Round
import Mathlib.Tactic.LinearCombination

namespace Reflection

/-- The nonlocal freedom is a single scalar times one given direction. -/
def Three (k : ℤ) := k = 0 ∨ k = 1 ∨ k = 2

def Shifted (x : Coord) := (x.2-2)%18 = 0 ∨ (x.2+2)%18 = 0

def first (l : ℕ) (X U : Family) (k : ℤ) :=
  update l X (fun i => times k (U i))

variable {x u v : Coord} {k : ℤ} {l : ℕ} {X U : Family}

theorem shift_preserves (hx : Regular x) (hu : Direction u) (hv : Direction v)
    (hk : Three k) : Regular (x + times k u + mate (times k v)) := by
  rcases hk with rfl|rfl|rfl <;>
    simp only [Regular,Direction,mate,times,Prod.fst_add,Prod.snd_add,
      zero_mul,one_mul] at * <;> omega

theorem middle_residue (hx : Regular x) (hu : Direction u) :
    ∃ k, Three k ∧ Shifted (x + times k u + mate (times k u)) := by
  have g : x.2%2 = 0 ∧ x.2%3 ≠ 0 ∧ (u.1+6)%18 = 0 := by
    unfold Regular at hx
    unfold Direction at hu
    omega
  have e : ∀ k : ℤ, (x + times k u + mate (times k u)).2 = x.2 + k*u.1 := by
    intro k
    simp [times,mate]
  have pick : ∃ t : ℤ, (t = 2 ∨ t = -2) ∧ (x.2-t)%6 = 0 := by
    have h2 : (x.2%6)%2 = 0 := (Int.emod_emod_of_dvd _ (by decide : (2:ℤ) ∣ 6)).trans g.1
    have h3 : (x.2%6)%3 ≠ 0 := by
      rw [Int.emod_emod_of_dvd _ (by decide : (3:ℤ) ∣ 6)]
      exact g.2.1
    have e : x.2 % 6 = 2 ∨ x.2 % 6 = 4 := by
      have c : x.2%6 = 0 ∨ x.2%6 = 2 ∨ x.2%6 = 4 := by omega
      exact c.resolve_left (fun eq => h3 (by rw [eq]; decide))
    rcases e with eh|eh
    · exact ⟨2,Or.inl rfl,by omega⟩
    · exact ⟨-2,Or.inr rfl,by omega⟩
  obtain ⟨t,choice,res⟩ := pick
  let k := ((x.2-t)/6)%3
  have sm : Three k := by unfold Three k; omega
  refine ⟨k,sm,?_⟩
  have r : (x.2 + k*u.1 - t)%18 = 0 := by
    obtain ⟨w,ew⟩ := Int.dvd_iff_emod_eq_zero.mpr g.2.2
    have d : x.2 - t = 6*k+18*((x.2-t)/6/3) := by unfold k; omega
    apply Int.dvd_iff_emod_eq_zero.mp
    refine ⟨(x.2-t)/6/3 + k*w, ?_⟩
    linear_combination d + k*ew
  rw [Shifted,e]
  rcases choice with rfl|rfl
  · exact Or.inl r
  · exact Or.inr (by simpa using r)

theorem shared_step (hl : Odd l) (rev : Invariant l X)
    (h : ∀ i < l, Regular (X i)) (u : ∀ i < l, Direction (U i)) :
    ∃ k, Three k ∧ Invariant l (first l X U k) ∧
      (∀ i < l, Regular (first l X U k i)) ∧ Shifted (first l X U k (l/2)) := by
  obtain ⟨hc,eq⟩ := odd_turn hl
  obtain ⟨k,hk,hc'⟩ := middle_residue (h _ hc) (u _ hc)
  refine ⟨k,hk,rev.change _,?_,?_⟩
  · exact fun i hi => shift_preserves (h i hi) (u i hi) (u _ (turn_lt hi)) hk
  · rwa [first,update,eq]

end Reflection
