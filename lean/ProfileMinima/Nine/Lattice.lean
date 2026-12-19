import Nine.Thirds

namespace Nine
open Finset

/-! The exact subgroups for differences of rows with a fixed projection.
The index g is t-1 for k = 6t + r. -/

def power (g : ℕ) : ℤ := 3^g
def order (g : ℕ) (r : Remainder) := 6*(g+1)+r.val
def Layer (a : ℕ) (x : Vec) : Prop := ∃ z, Flat z ∧ delta a z = x

variable {a b g : ℕ} {r : Remainder} {x y : Vec}

theorem power_pos (g : ℕ) : 0 < power g := by unfold power; positivity
theorem power_step (g : ℕ) : power (g+1) = power g * 3 := pow_succ _ _
theorem order_step (g : ℕ) (r : Remainder) : order (g+1) r = 6 + order g r := by
  unfold order
  omega

theorem Layer.flat (h : Layer a x) : Flat x := by
  obtain ⟨z,hz,rfl⟩ := h
  exact hz.delta _

theorem Layer.cyclic (h : Layer a x) : Cyclic (a+1) x := (flat_power h.flat a).mpr h

theorem Layer.less (h : Layer a x) (le : b ≤ a) : Layer b x :=
  (flat_power h.flat b).mp (h.cyclic.less (by omega))

theorem layer_step (a : ℕ) (x : Vec) :
    Layer (a+6) x ↔ ∃ z, Layer a z ∧ (3:ℤ) • z = x := by
  constructor
  · rintro ⟨y,h,rfl⟩
    refine ⟨delta a (forward y),⟨_,forward_flat y,rfl⟩,?_⟩
    rw [delta_add,six h,delta_smul]
  · rintro ⟨_,⟨y,h,rfl⟩,rfl⟩
    exact ⟨inverse y,inverse_flat y,by rw [delta_add,undo_six h,delta_smul]⟩

theorem layer_many (g a : ℕ) (x : Vec) :
    Layer (a+6*g) x ↔ ∃ z, Layer a z ∧ power g • z = x := by
  induction g generalizing x with
  | zero => simp [power]
  | succ g ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,layer_step]
    constructor
    · rintro ⟨z,h,rfl⟩
      obtain ⟨y,hy,rfl⟩ := (ih z).mp h
      exact ⟨y,hy,by rw [power_step,mul_comm, mul_smul]⟩
    · rintro ⟨z,h,rfl⟩
      exact ⟨power g • z,(ih _).mpr ⟨z,h,rfl⟩,by rw [power_step,mul_comm,mul_smul]⟩

theorem cyclic_flat (g : ℕ) (r : Remainder) (h : Flat x) :
    Cyclic (order g r) x ↔ ∃ z, Layer (5+r.val) z ∧ power g • z = x := by
  rw [order, show 6*(g+1)+r.val = 5+r.val + 6*g+1 by omega, flat_power h]
  exact layer_many _ _ _

theorem same_projection (hx : Cyclic (order g r) x) (hy : Cyclic (order g r) y)
    (e : proj x = proj y) : ∃ z, Layer (5+r.val) z ∧ x = y + power g • z := by
  have h : Flat (x - y) := by rw [Flat,proj_sub,e,sub_self]
  obtain ⟨z,hz,d⟩ := (cyclic_flat g r h).mp (hx.sub hy)
  exact ⟨z,hz,by rw [d,add_sub_cancel]⟩

theorem scale_layer (g : ℕ) (r : Remainder) (h : Layer (5+r.val) x) :
    Cyclic (order g r) (power g • x) := by
  have d : Flat (power g • x) := by rw [Flat,proj_smul,h.flat,smul_zero]
  exact (cyclic_flat g r d).mpr ⟨x,h,rfl⟩

end Nine
