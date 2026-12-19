import Nine.Witness

namespace Nine
open Finset

/-! Low-modulus necessary conditions for arbitrary lifts.
The order-five row needs one extra test between positions 4 and 1. -/

variable {g : ℕ} {r : Remainder} {c : Column} {d : Fin 9} {x v z : Vec}

structure Tests (r : Remainder) (c : Column) (v : Vec) : Prop where
  flat : Flat v
  parity : ∀ i, v i % 2 = row r c i % 2
  thirds : r ≠ 0 → ∀ i, v i % 3 = row r c i % 3
  extra : r = 5 → (v 4 - v 1) % 9 = (row r c 4 - row r c 1) % 9

theorem layer_three (h : Layer (5+r.val) z) (ne : r ≠ 0) :
    ∀ i, z i % 3 = 0 := by
  have t : 0 < r.val := Nat.pos_of_ne_zero (fun e => ne (Fin.ext e))
  rw [show 5+r.val = r.val-1+6 by omega,layer_step] at h
  obtain ⟨y,_,rfl⟩ := h
  intro i
  rw [Pi.smul_apply,smul_eq_mul]
  omega

theorem four_difference (h : Flat z) :
    (delta 4 z 4 - delta 4 z 1) % 3 = 0 := by
  obtain ⟨a,b,c⟩ := (flat_iff z).mp h
  simp [delta,diff]
  omega

theorem layer_nine (h : Layer 10 z) : (z 4-z 1)%9 = 0 := by
  obtain ⟨_,⟨y,hy,rfl⟩,rfl⟩ := (layer_step 4 z).mp h
  simp only [Pi.smul_apply,smul_eq_mul]
  have := four_difference hy
  omega

theorem with_tests (h : Profile g r d x) (m : member c d)
    (e : proj x = target g r) : ∃ v, Tests r c v ∧ x = build g r v := by
  obtain ⟨z,hz,rfl⟩ := (all_lifts (row_flat r c) (table_cyclic g r c) e).mp h.power
  refine ⟨row r c + z,⟨?_,?_,?_,?_⟩,rfl⟩
  · have a : proj (row r c) = 0 := row_flat _ _
    have b : proj z = 0 := hz.flat
    rw [Flat,proj_sum,a,b,add_zero]
  · intro i
    have d := (h.parity i).trans ((table_profile g r m).parity i).symm
    rw [build_mod,build_mod] at d
    omega
  · intro ne i
    have u := layer_three hz ne i
    rw [Pi.add_apply]
    omega
  · rintro rfl
    have u := layer_nine hz
    simp only [Pi.add_apply]
    omega

end Nine
