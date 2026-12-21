import Sw.TintRead

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

variable {d m p i j b t a k n r u : ℕ} {F G : ℤ[X]} {y : Word}

def rolled (d : ℕ) (y : Word) (j : ℕ) := y (j%d)
def block (p m : ℕ) (y : Word) (j : ℕ) := ∑ i ∈ range p, y (j+m*i)
def center (p m : ℕ) (y : Word) (j : ℕ) := (p:ℤ)*y j-block p m y j

theorem roll_period (d : ℕ) (y : Word) : Wraps d (rolled d y) := by
  intro j
  simp [rolled]

theorem Wraps.block_step (h : Wraps (p*m) y) : Wraps m (block p m y) := by
  intro j
  have g : block p m y j + y j = y j + block p m y (j+m) := by
    have e := sum_range_succ (fun i => y (j+m*i)) p
    rw [sum_range_succ',mul_comm m p,h,mul_zero,add_zero] at e
    unfold block
    rw [←e]
    simp only [Nat.mul_succ,←Nat.add_assoc]
    rw [add_comm]
    apply congrArg (y j + ·)
    exact sum_congr rfl fun i _ => by rw [add_right_comm]
  exact add_left_cancel ((add_comm _ _).trans g) |>.symm

theorem Wraps.centered (h : Wraps (p*m) y) :
    Wraps (p*m) (center p m y) ∧ ZeroSum p m (center p m y) := by
  constructor
  · intro j
    rw [center,center,h,mul_comm p m,h.block_step.times]
  · intro j
    simp only [center,h.block_step.times,sum_sub_distrib,←mul_sum,sum_const,card_range,nsmul_eq_mul]
    exact sub_self _

theorem Wraps.no_average (h : Wraps (p*m) y)
    (g : ∀ j < m, ∑ i ∈ range p, y (m*i+j) = 0) (pm : 0 < m) :
    ZeroSum p m y := by
  intro j
  change block p m y j = 0
  rw [← h.block_step.modulo j]
  exact (sum_congr rfl fun i _ => congrArg y (Nat.add_comm _ (m*i))).trans
    (g _ (Nat.mod_lt j pm))

theorem Wraps.basis (h : Wraps m y) (p : ℕ) :
    poly (p*m) y = layer p m * poly m y := by
  simp only [poly,Obstruction.polynomial]
  rw [rectangles,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [layer,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [show y (m*i+j) = y j from by rw [add_comm]; exact h.times i j,pow_add]
  ring

theorem Wraps.paid (h : Wraps d y) (hp : Nat.Prime p) (e : d=p^(a+1)) :
    phi d ∣ poly d (center p (p^a) y) - C (p:ℤ)*poly d y := by
  have w : Wraps (p*p^a) y := by rwa [←pow_succ',← e]
  have g : poly d (block p (p^a) y) = phi d * poly (p^a) (block p (p^a) y) := by
    rw [e,phi_layer hp,pow_succ' p a]
    exact w.block_step.basis _
  have f : poly d (center p (p^a) y) =
      C (p:ℤ)*poly d y - poly d (block p (p^a) y) := by
    simp only [poly,Obstruction.polynomial,center,map_sub,map_mul,sub_mul,sum_sub_distrib,mul_sum,mul_assoc]
  rw [f,g,sub_right_comm,sub_self,zero_sub,dvd_neg]
  exact dvd_mul_right _ _

end
end Shortest.Frequency
