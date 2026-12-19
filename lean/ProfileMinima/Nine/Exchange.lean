import Nine.Lattice

namespace Nine
open Finset

/-! The leading projection and the exact six-step lift.
All scales are integral for t = g + 1. -/

def oddRow (r : Remainder) : Prop := r.val % 2 = 1
instance (r : Remainder) : Decidable (oddRow r) := inferInstanceAs (Decidable (r.val%2=1))
def sgn (r : Remainder) : ℤ := if oddRow r then -1 else 1
def height (r : Remainder) : ℤ := if oddRow r then 1 else 2
def shape (r : Remainder) : Triple := if oddRow r then ![0,1,-1] else ![-2,1,1]
def band (r : Remainder) : Vec :=
  if oddRow r then ![0,1,-1,0,1,-1,0,1,-1] else ![-2,1,1,-2,1,1,-2,1,1]
def unitCost (g : ℕ) (r : Remainder) : ℤ := 3^(2*g+1+r.val/2+r.val%2)
def scale (g : ℕ) (r : Remainder) := power g * unitCost g r
def target (g : ℕ) (r : Remainder) := (3*scale g r) • shape r
def build (g : ℕ) (r : Remainder) (v : Vec) : Vec :=
  power g • (unitCost g r • band r + v)

theorem sgn_order (g : ℕ) (r : Remainder) : (-1:ℤ)^order g r = sgn r := by
  rw [order,pow_add,pow_mul,show (-1:ℤ)^6 = 1 by decide,one_pow,one_mul]
  fin_cases r <;> decide

theorem unit_step (g : ℕ) (r : Remainder) : unitCost (g+1) r = unitCost g r * 9 := by
  unfold unitCost
  rw [show 2*(g+1)+1+r.val/2+r.val%2 = (2*g+1+r.val/2+r.val%2)+2 by omega,pow_add]
  rfl

theorem scale_step (g : ℕ) (r : Remainder) : scale (g+1) r = scale g r * 27 := by
  rw [scale,scale,unit_step,power_step]
  ring

theorem unit_pos (g : ℕ) (r : Remainder) : 0 < unitCost g r := by unfold unitCost; positivity
theorem scale_pos (g : ℕ) (r : Remainder) : 0 < scale g r := mul_pos (power_pos _) (unit_pos _ _)

theorem unit_large {g : ℕ} (a : 1 ≤ g) (r : Remainder) : 27 ≤ unitCost g r := by
  change (3:ℤ)^3 ≤ (3:ℤ)^(2*g+1+r.val/2+r.val%2)
  exact pow_le_pow_right₀ (by decide) (by omega)

theorem proj_band (r : Remainder) : proj (band r) = (3:ℤ) • shape r := by
  funext i
  fin_cases r <;> fin_cases i <;> decide

theorem band_six (r : Remainder) : delta 6 (band r) = (-27:ℤ) • band r := by
  unfold band
  split <;> funext i <;> fin_cases i <;> decide

theorem build_proj (g : ℕ) (r : Remainder) {v : Vec} (h : Flat v) :
    proj (build g r v) = target g r := by
  unfold Flat at h
  rw [build,proj_smul,proj_sum,proj_smul,proj_band,h,add_zero,← mul_smul,← mul_smul,target,scale]
  congr 1
  ring

theorem exchange (g : ℕ) (r : Remainder) {v : Vec} (h : Flat v) :
    build (g+1) r v + delta 6 (build g r v) = power (g+1) • (v + forward v) := by
  rw [build,build,delta_smul,delta_sum,delta_smul,band_six,six h,power_step,unit_step]
  funext i
  simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  ring

theorem propagate {r : Remainder} {v : Vec} (h : Flat v)
    (start : Cyclic (order 0 r) (build 0 r v)) (carry : Layer (5+r.val) (v + forward v))
    (g : ℕ) : Cyclic (order g r) (build g r v) := by
  induction g with
  | zero => exact start
  | succ g ih =>
    have b := scale_layer (g+1) r carry
    rw [← exchange g r h] at b
    have d := ih.more 6
    rw [← order_step] at d
    simpa only [add_sub_cancel_right] using b.sub d

theorem all_lifts {g : ℕ} {r : Remainder} {v x : Vec} (h : Flat v)
    (w : Cyclic (order g r) (build g r v)) (p : proj x = target g r) :
    Cyclic (order g r) x ↔ ∃ z, Layer (5+r.val) z ∧ x = build g r (v+z) := by
  have e (z : Vec) : build g r (v+z) = build g r v + power g • z := by
    rw [build,build,← add_assoc,smul_add]
  constructor
  · intro hx
    obtain ⟨z,hz,d⟩ := same_projection hx w (p.trans (build_proj g r h).symm)
    exact ⟨z,hz,d.trans (e _).symm⟩
  · rintro ⟨z,hz,rfl⟩
    rw [e]
    exact w.add (scale_layer _ _ hz)

end Nine
