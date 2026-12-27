import SignReserve.SmallPoint
import SignReserve.Stride

namespace SignReserve
open Finset

abbrev Pins (ι : Type) := List (ι × ℤ)

/-- One yes/no linear feasibility question at each list node, in reverse order. -/
def takePins {α : Type} (ok : List α → Bool) : List α → List α
  | [] => []
  | i :: l =>
    let p := takePins ok l
    if ok (i :: p) then i :: p else p

theorem take_length {α : Type} (ok : List α → Bool) (l : List α) :
    (takePins ok l).length ≤ l.length := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons i l ih =>
    rw [takePins,List.length_cons]
    split
    · exact Nat.succ_le_succ ih
    · exact Nat.le_succ_of_le ih

theorem take_spec {α : Type} {ok : List α → Bool} {good : List α → Prop}
    (exactly : ∀ l, ok l = true ↔ good l)
    (start : good []) (down : ∀ l u, (∀ a ∈ l, a ∈ u) → good u → good l)
    (l : List α) :
    good (takePins ok l) ∧ (∀ a ∈ takePins ok l, a ∈ l) ∧
      ∀ a ∈ l, good (a :: takePins ok l) → a ∈ takePins ok l := by
  induction l with
  | nil => simp [takePins,start]
  | cons i l ih =>
    let p := takePins ok l
    let u := takePins ok (i :: l)
    have sub (a) (ha : a ∈ p) : a ∈ u := by
      unfold u
      rw [takePins]
      split
      · exact List.mem_cons_of_mem _ ha
      · exact ha
    refine ⟨?_,?_,?_⟩
    · rw [takePins]
      split
      next h => exact (exactly _).mp h
      next => exact ih.1
    · intro a ha
      rw [takePins] at ha
      split at ha
      · exact List.mem_cons.mpr ((List.mem_cons.mp ha).imp_right (ih.2.1 a))
      · exact List.mem_cons_of_mem _ (ih.2.1 a ha)
    · intro a ha g
      have g' : good (a :: p) := down _ _ (by
        intro b hb
        exact List.mem_cons.mpr ((List.mem_cons.mp hb).imp_right (sub b))) g
      rcases List.mem_cons.mp ha with rfl | inl
      · rw [takePins]
        rw [if_pos ((exactly _).mpr g')]
        exact List.mem_cons_self
      · exact sub a (ih.2.2 a inl g')

variable {ι κ : Type} [DecidableEq ι]

def trials (B : Finset ι) (keys : List ι) : Pins ι :=
  keys.flatMap fun i => if i ∈ B then [(i,1),(i,-1)] else [(i,0)]

theorem trial_size (B : Finset ι) (keys : List ι) : (trials B keys).length ≤ 2*keys.length := by
  induction keys with
  | nil => simp [trials]
  | cons i l ih =>
    unfold trials at *
    rw [List.flatMap_cons,List.length_append,List.length_cons]
    split <;> simp only [List.length_nil,List.length_cons] <;> omega

theorem trial_mem (B : Finset ι) (keys : List ι) (t : ι × ℤ) :
    t ∈ trials B keys ↔ t.1 ∈ keys ∧ (if t.1 ∈ B then Bit (t.2) else t.2 = 0) := by
  rcases t with ⟨i,z⟩
  rw [trials,List.mem_flatMap]
  constructor
  · rintro ⟨j,hj,e⟩
    by_cases h : j ∈ B
    · simp [h] at e
      rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [h,hj,Bit]
    · simp [h] at e
      obtain ⟨rfl,rfl⟩ := e
      simp [h,hj]
  · rintro ⟨hi,v⟩
    exact ⟨i,hi,by by_cases h : i ∈ B <;> simpa [h,Bit] using v⟩

def pinRows (A : ι → κ → ℤ) (p : Pins ι) (i : ι) : κ ⊕ Fin p.length → ℤ
  | .inl j => A i j
  | .inr j => if i = (p.get j).1 then 1 else 0

def pinRhs (y : κ → ℤ) (p : Pins ι) : κ ⊕ Fin p.length → ℤ
  | .inl j => y j
  | .inr j => (p.get j).2

end SignReserve
