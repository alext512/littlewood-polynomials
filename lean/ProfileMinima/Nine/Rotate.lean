import Nine.Parities

namespace Nine
open Finset

/-! The change to centered coordinates preserves cyclic divisibility
and both costs, and turns the reflection rule into i ↦ -i. -/

def rotate (a : Fin 9) (x : Vec) : Vec := fun i => x (a+i)

theorem shift_diff : ∀ a i : Fin 9, a+(i-1) = a+i-1 := by decide +kernel
theorem shift_undo : ∀ a i : Fin 9, a+(-a+i) = i := by decide +kernel
theorem shift_back : ∀ a i : Fin 9, -a+(a+i) = i := by decide +kernel
theorem shift_reflect : ∀ d i : Fin 9, d-1-(center d+i) = center d+(-i) := by
  decide +kernel

theorem rotate_inverse (a : Fin 9) (x : Vec) : rotate (-a) (rotate a x) = x := by
  funext i
  simp [rotate,shift_undo]

theorem rotate_return (a : Fin 9) (x : Vec) : rotate a (rotate (-a) x) = x := by
  funext i
  simp [rotate,shift_back]

theorem rotate_delta (a : Fin 9) (k : ℕ) (x : Vec) :
    delta k (rotate a x) = rotate a (delta k x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [delta,delta,ih]
    funext i
    simp [diff,rotate,shift_diff]

theorem Cyclic.rotate {x : Vec} {k : ℕ} (h : Cyclic k x) (a : Fin 9) :
    Cyclic k (Nine.rotate a x) := by
  obtain ⟨y,rfl⟩ := h
  exact ⟨Nine.rotate a y,rotate_delta _ _ _⟩

theorem rotate_iff (a : Fin 9) (k : ℕ) (x : Vec) :
    Cyclic k (rotate a x) ↔ Cyclic k x :=
  ⟨fun h => by simpa only [rotate_inverse] using h.rotate (-a),fun h => h.rotate a⟩

theorem rotate_peak_le (a : Fin 9) (x : Vec) : peak (rotate a x) ≤ peak x :=
  peak_le.mpr (fun i => le_peak x (a+i))

theorem rotate_first (a : Fin 9) (x : Vec) : first (rotate a x) = first x := by
  have t := rotate_peak_le (-a) (rotate a x)
  rw [rotate_inverse] at t
  exact congrArg (fun k : ℤ => 9*k) (le_antisymm (rotate_peak_le a x) t)

theorem rotate_mass (a : Fin 9) (x : Vec) : mass (rotate a x) = mass x := by
  unfold mass
  apply sum_bij (fun i _ => a+i)
  · intro _ _; exact mem_univ _
  · intro i _ j _ e
    simpa only [shift_back] using congrArg (fun z : Fin 9 => -a+z) e
  · intro i _
    exact ⟨-a+i,mem_univ _,shift_undo a i⟩
  · intros; rfl

theorem forall_shift (a : Fin 9) (p : Fin 9 → Prop) :
    (∀ i, p i) ↔ ∀ i, p (a+i) := by
  refine ⟨fun h _ => h _,fun h i => ?_⟩
  simpa only [shift_undo] using h (-a+i)

end Nine
