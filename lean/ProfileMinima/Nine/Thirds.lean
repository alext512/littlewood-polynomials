import Nine.Differences

namespace Nine
open Finset

/-! On rows with zero projection the sixth difference is three
times an integral automorphism. The first six entries give coordinates. -/

def pack (a b c d e f : ℤ) : Vec := ![a,b,c,d,e,f,-a-d,-b-e,-c-f]

theorem pack_flat (a b c d e f : ℤ) : Flat (pack a b c d e f) := by
  rw [flat_iff]
  simp [pack]

def forward (x : Vec) : Vec := pack
  (7*x 0-5*x 1+2*x 2+7*x 3-7*x 4+7*x 5)
  (-7*x 0+7*x 1-5*x 2-5*x 3+7*x 4-7*x 5)
  (7*x 0-7*x 1+7*x 2+2*x 3-5*x 4+7*x 5)
  (-7*x 0+7*x 1-7*x 2+2*x 4-5*x 5)
  (5*x 0-7*x 1+7*x 2-2*x 3+2*x 5)
  (-2*x 0+5*x 1-7*x 2+5*x 3-2*x 4)

def inverse (x : Vec) : Vec := pack
  (-7*x 1-11*x 2-10*x 3-11*x 4-7*x 5)
  (7*x 0-7*x 2-4*x 3-10*x 4-11*x 5)
  (11*x 0+7*x 1+4*x 3-4*x 4-10*x 5)
  (10*x 0+11*x 1+7*x 2+10*x 3+4*x 4-4*x 5)
  (4*x 0+10*x 1+11*x 2+11*x 3+10*x 4+4*x 5)
  (-4*x 0+4*x 1+10*x 2+7*x 3+11*x 4+10*x 5)

theorem forward_flat (x : Vec) : Flat (forward x) := pack_flat _ _ _ _ _ _
theorem inverse_flat (x : Vec) : Flat (inverse x) := pack_flat _ _ _ _ _ _

set_option maxHeartbeats 1500000 in
theorem six {x : Vec} (h : Flat x) : delta 6 x = (3:ℤ) • forward x := by
  obtain ⟨a,b,c⟩ := (flat_iff x).mp h
  funext i
  fin_cases i <;> simp [delta,diff,forward,pack] <;> omega

set_option maxHeartbeats 1500000 in
theorem back {x : Vec} (h : Flat x) : forward (inverse x) = x := by
  obtain ⟨a,b,c⟩ := (flat_iff x).mp h
  funext i
  fin_cases i <;> simp [forward,inverse,pack] <;> omega

theorem undo_six {x : Vec} (h : Flat x) : delta 6 (inverse x) = (3:ℤ) • x := by
  rw [six (inverse_flat _),back h]

end Nine
