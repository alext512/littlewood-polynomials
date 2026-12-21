import Sw.Character

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

variable {n a b m g : ℕ}

theorem tripleStep (m : ℕ) (hm : 4 ≤ m) : (m+2)^3 ≤ 2*(m+1)^3 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hm
  nlinarith [Nat.zero_le (j^3)]

theorem log_cost (ga : 4 ≤ a) (gb : a+1 ≤ 2^23) (le : a ≤ m) :
    (m+1)^3 * 2^(a-69) ≤ 2^m * 2^(69-a) := by
  induction m,le using Nat.le_induction with
  | base =>
    have h := Nat.pow_le_pow_left gb 3
    rw [←pow_mul] at h
    apply (Nat.mul_le_mul_right _ h).trans
    rw [←pow_add,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  | succ m l ih =>
    rw [pow_succ 2 m]
    calc
      _ ≤ 2*(m+1)^3*2^(a-69) := Nat.mul_le_mul_right _ (tripleStep m (ga.trans l))
      _ = 2*((m+1)^3*2^(a-69)) := by ring
      _ ≤ 2*(2^m*2^(69-a)) := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

theorem cube_charge (pg : 1000 ≤ g) (bg : 2*g+460+1 ≤ 2^23)
    (pn : 2^(2*g+460) ≤ n) : (2:ℝ)^(369+2*g)*(lg n)^3 ≤ n := by
  have pos : 0 < n := lt_of_lt_of_le (by positivity) pn
  let m := Nat.log 2 n
  have le : 2*g+460 ≤ m := Nat.le_log_of_pow_le (by decide : 1 < 2) pn
  have h : lg n ≤ ((m+1:ℕ):ℝ) :=
    (lg_le (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le).trans (lg_bin _).le
  have cap := log_cost (by omega) bg le
  rw [Nat.sub_eq_zero_of_le (by omega : 69 ≤ 2*g+460),pow_zero,mul_one] at cap
  have bound : 2^(369+2*g)*(m+1)^3 ≤ n := by
    rw [mul_comm]
    exact le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
      (cap.trans (Nat.pow_log_le_self _ pos.ne'))
  apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (lg_pos n) h 3) (by positivity))
  exact_mod_cast bound

def account (n : ℕ) := (2:ℝ)^100 * lg n
def fine (g n : ℕ) := ((2:ℝ)^g * lg n)⁻¹

theorem fine_cost (pg : 1000 ≤ g) (bg : 2*g+460+1 ≤ 2^23)
    (pn : 2^(2*g+460) ≤ n) (pos : 0 < lg n) :
    32*((↑(2^88:ℕ)):ℝ)^3*account n ≤ n*(fine g n)^2 := by
  have b := cube_charge pg bg pn
  rw [fine,inv_pow,←div_eq_mul_inv,le_div_iff₀ (by positivity),account]
  push_cast
  rw [show (369:ℕ)+2*g=5+88*3+100+g*2 by omega,
    pow_add,pow_add,pow_add,pow_mul (2:ℝ) 88,pow_mul (2:ℝ) g] at b
  convert b using 1
  ring

end
end Shortest.Frequency
