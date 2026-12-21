import Reflection.Middle

namespace Reflection

/-- All conclusions refer to the same family. -/
def Corrected (l : ℕ) (X : Family) :=
  Invariant l X ∧ Pinned (X (l/2)) ∧ ∀ i < l, Close (X i)

/-- The three local rules for the smaller member, the reflected member
and the central row. -/
def Local (l i : ℕ) (x t : Coord) :=
  (i < turn l i → Close (x + times 18 t)) ∧
  (turn l i < i → t = 0) ∧
  (turn l i = i → t.2 = 0 ∧ Pinned (x + times 18 t + mate (times 18 t)))

variable {l : ℕ} {X U : Family}

theorem choose_local (hl : Odd l) (rev : Invariant l X)
    (h : ∀ i < l, Regular (X i)) (mid : Shifted (X (l/2))) (i : ℕ) :
    ∃ t, i < l → Local l i (X i) t := by
  by_cases hi : i < l
  · rcases lt_trichotomy i (turn l i) with lt|fix|gt
    · obtain ⟨t,a⟩ := small_pair (h i hi)
      exact ⟨t, fun _ => ⟨fun _ => a,fun e => by omega,fun e => by omega⟩⟩
    · have eq := (turn_fix hi hl).mp fix.symm
      obtain ⟨t,zero,done⟩ := middle_exact (rev.middle hl) mid
      rw [eq]
      have hf := (odd_turn hl).2
      exact ⟨t, fun _ => ⟨fun e => by omega,fun e => by omega,fun _ => ⟨zero,done⟩⟩⟩
    · exact ⟨0,fun _ => ⟨fun e => by omega,fun _ => rfl,fun e => by omega⟩⟩
  · exact ⟨0,fun e => (hi e).elim⟩

theorem simultaneous (hl : Odd l) (rev : Invariant l X)
    (h : ∀ i < l, Regular (X i)) (mid : Shifted (X (l/2))) :
    ∃ T : Family, Supported l T ∧ Corrected l (localStep l X T) := by
  choose T ht using choose_local hl rev h mid
  obtain ⟨hc,eq⟩ := odd_turn hl
  obtain ⟨zero,done⟩ := (ht _ hc).2.2 eq
  have supp : Supported l T := ⟨fun i hi => (ht i hi).2.1,zero⟩
  have inv : Invariant l (localStep l X T) := rev.change _
  have final : Pinned (localStep l X T (l/2)) := by rwa [center hl]
  have firsts (i : ℕ) (hi : i < l) (e : i < turn l i) : Close (localStep l X T i) := by
    rw [off_center supp hi e]
    exact (ht i hi).1 e
  refine ⟨T, supp, inv, final, ?_⟩
  intro i hi
  rcases lt_trichotomy i (turn l i) with lt|fix|gt
  · exact firsts i hi lt
  · rw [(turn_fix hi hl).mp fix.symm]
    exact final.bound
  · have u := (firsts _ (turn_lt hi) (by rwa [turn_turn hi])).mate_of
    rwa [← inv _ (turn_lt hi), turn_turn hi] at u

/-- One global multiple and a single family of local multiples,
both chosen before their mates. -/
def change (U : Family) (k : ℤ) (T : Family) (i : ℕ) :=
  times k (U i) + times 18 (T i)

theorem correction (hl : Odd l) (rev : Invariant l X)
    (h : ∀ i < l, Regular (X i)) (u : ∀ i < l, Direction (U i)) :
    ∃ k T, Three k ∧ Supported l T ∧ Corrected l (update l X (change U k T)) := by
  obtain ⟨k,small,sym,reg,mid⟩ := shared_step hl rev h u
  obtain ⟨T,supp,done⟩ := simultaneous hl sym reg mid
  refine ⟨k,T,small,supp,?_⟩
  unfold change
  rw [update_add]
  exact done

end Reflection
