import Nine.Arithmetic

namespace Nine
open Finset

/-! Explicit integral preimages. The two finite equality tests seed
the induction for every row and provide the correction for each step. -/

def seed : Remainder → Column → Vec :=
  ![![![-8,-17,-17,-8,4,14,18,14,4], ![-5,-11,-11,-5,3,10,13,10,3], ![10,18,18,10,-3,-14,-18,-14,-3]],
    ![![-31,-40,-31,-7,21,39,39,21,-7], ![5,7,5,1,-3,-6,-6,-3,1], ![-7,-9,-7,-1,6,10,10,6,-1]],
    ![![28,28,15,-4,-21,-28,-21,-4,15], ![51,51,27,-9,-41,-54,-41,-9,27], ![12,12,6,-2,-9,-12,-9,-2,6]],
    ![![36,28,7,-17,-32,-32,-17,7,28], ![66,51,12,-33,-62,-62,-33,12,51], ![78,60,14,-38,-71,-71,-38,14,60]],
    ![![275,147,-50,-223,-291,-223,-50,147,275], ![33,18,-6,-27,-35,-27,-6,18,33], ![117,63,-21,-95,-124,-95,-21,63,117]],
    ![![18,4,-11,-21,-21,-11,4,18,24], ![-223,-50,147,275,275,147,-50,-223,-291], ![-50,-11,34,63,63,34,-11,-50,-65]]]

def carrySeed : Remainder → Column → Row 6 :=
  ![![![11,10,0,-9,-14,-10], ![8,6,0,-6,-9,-7], ![-13,-8,0,9,13,11]],
    ![![24,8,-10,-25,-27,-19], ![-4,-2,2,4,5,2], ![6,2,-2,-7,-6,-5]],
    ![![-13,1,13,20,17,6], ![-23,1,25,37,32,12], ![-6,0,6,9,7,2]],
    ![![-8,9,22,24,15,-1], ![-14,17,40,45,29,-1], ![-18,20,48,53,32,-2]],
    ![![6,135,201,173,64,-75], ![1,16,24,21,8,-9], ![3,57,85,74,28,-32]],
    ![![6,15,16,9,-1,-10], ![-75,-179,-199,-126,6,135], ![-17,-40,-45,-29,1,31]]]

def expand (w : Row 6) : Vec := pack (w 0) (w 1) (w 2) (w 3) (w 4) (w 5)

set_option maxHeartbeats 8000000 in
theorem seeds : ∀ r c i, delta (order 0 r) (seed r c) i = build 0 r (row r c) i := by
  decide +kernel

set_option maxHeartbeats 8000000 in
theorem corrections : ∀ r c i, delta (5+r.val) (expand (carrySeed r c)) i =
    (row r c + forward (row r c)) i := by
  decide +kernel

theorem table_cyclic (g : ℕ) (r : Remainder) (c : Column) :
    Cyclic (order g r) (build g r (row r c)) :=
  propagate (row_flat r c) ⟨seed r c,funext (seeds r c)⟩
    ⟨expand (carrySeed r c),pack_flat _ _ _ _ _ _,funext (corrections r c)⟩ g

theorem table_profile (g : ℕ) (r : Remainder) {c : Column} {d : Fin 9} (m : member c d) :
    Profile g r d (build g r (row r c)) := by
  refine ⟨table_cyclic _ _ _,fun i => ?_⟩
  rw [build_mod]
  rcases m with rfl|rfl
  · exact (row_parity r c i).1
  · exact (row_parity r c i).2

theorem table_mirror (g : ℕ) (r : Remainder) (c : Column) :
    Mirror r (build g r (row r c)) := by
  intro i
  simp only [build,Pi.smul_apply,Pi.add_apply,smul_eq_mul,row_reflect r c i,band_reflect r i]
  ring

end Nine
