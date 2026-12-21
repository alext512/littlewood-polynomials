import Sw.Forced

/-! Force each binary level by parity on its predecessor. -/
namespace Shortest
open Reflection

variable {n k t d : ℕ} {u : Word}

theorem even_step (hd : 0 < d) (div : d ∣ n) (s : Signs n u)
    (even : 2 ∣ row n u 0 d 0) : d*2 ∣ n := by
  have e := (row_capacity s hd hd).2.2
  rw [size_split n hd hd,Nat.mod_eq_zero_of_dvd div,if_neg (Nat.lt_irrefl _)] at e
  have h : 2 ∣ n/d := by omega
  exact Nat.mul_dvd_of_dvd_div div h

theorem dyadic (s : Signs n u) (o : Vanishes n k u) (le : 2^t ≤ k) :
    2^(t+1) ∣ n := by
  induction t with
  | zero =>
    have e : row n u 0 1 0 = 0 := by
      simpa [row,weight,moment,Nat.mod_one] using o 0 (by simpa using le)
    exact even_step (by decide : 0 < 1) (one_dvd n) s (by rw [e]; exact dvd_zero _)
  | succ t ih =>
    have dv : 2 ∣ row n u 0 (2*2^t) 0 := by
      have h := row_dvd (p:=2) (m:=2^t) (by decide) ⟨t,rfl⟩ o (b:=0) (j:=1) (by
        rw [pow_succ] at le
        omega) 0
      simpa using h
    rw [←pow_succ'] at dv
    rw [pow_succ (n:=t+1)]
    exact even_step (Nat.two_pow_pos _) (ih (le_trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ t)) le)) s dv

end Shortest
