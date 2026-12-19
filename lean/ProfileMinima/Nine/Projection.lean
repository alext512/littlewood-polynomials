import Nine.Exchange

namespace Nine
open Finset

/-! Restrictions at modulus three, before any cost minimization. -/

def SameThree (z : Triple) : Prop := z 0 % 3 = z 1 % 3 ∧ z 1 % 3 = z 2 % 3

def turn (z : Triple) : Triple := ![-z 2,-z 0,-z 1]

theorem turn_sum {z : Triple} (h : sum3 z = 0) : sum3 (turn z) = 0 := by
  simp [sum3,turn] at *
  omega

theorem turn_mod {z : Triple} (h : SameThree z) : SameThree (turn z) := by
  simp [SameThree,turn] at *
  omega

theorem two_diff {z : Triple} (h : sum3 z = 0) :
    delta 2 z = (3:ℤ) • turn z := by
  unfold sum3 at h
  funext i
  fin_cases i <;> simp [delta,diff,turn] <;> omega

theorem norm_three (x : Triple) (s e : ℕ) (he : e ≤ 1) :
    ∃ z, sum3 z = 0 ∧ (e = 0 → SameThree z) ∧
      delta (2*(s+1)+e) x = (3:ℤ)^(s+e) • z := by
  induction s with
  | zero =>
    rcases (by omega : e = 0 ∨ e = 1) with rfl|rfl
    · refine ⟨delta 2 x,sum3_diff _,fun _ => ?_,by simp⟩
      simp [SameThree,delta,diff]
      omega
    · refine ⟨turn (diff x),turn_sum (sum3_diff _),by simp,?_⟩
      simpa only [zero_add,pow_one] using two_diff (sum3_diff x)
  | succ s ih =>
    obtain ⟨z,h,t,b⟩ := ih
    refine ⟨turn z,turn_sum h,fun d => turn_mod (t d),?_⟩
    rw [show 2*(s+1+1)+e = 2+(2*(s+1)+e) by omega,delta_add,b,delta_smul,two_diff h,
      ← mul_smul,show s+1+e = s+e+1 by omega,pow_succ]

theorem scale_eq (g : ℕ) (r : Remainder) :
    3 * scale g r = (3:ℤ)^(3*g+2+r.val/2+r.val%2) := by
  unfold scale power unitCost
  rw [← pow_add,← pow_succ',show g+(2*g+1+r.val/2+r.val%2)+1 = 3*g+2+r.val/2+r.val%2 by omega]

theorem projection {g : ℕ} {r : Remainder} {x : Vec}
    (h : Cyclic (order g r) x) :
    ∃ z, sum3 z = 0 ∧ (¬oddRow r → SameThree z) ∧ proj x = (3*scale g r) • z := by
  obtain ⟨y,rfl⟩ := h
  obtain ⟨z,hz,a,b⟩ := norm_three (proj y) (3*g+2+r.val/2) (r.val%2) (by omega)
  refine ⟨z,hz,fun t => a (by unfold oddRow at t; omega),?_⟩
  rw [proj_delta,scale_eq,order,show 6*(g+1)+r.val = 2*(3*g+2+r.val/2+1)+r.val%2 by omega]
  exact b

end Nine
