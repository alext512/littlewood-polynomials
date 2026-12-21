import Sw.Level

namespace Shortest
open Polynomial Finset Rays

def cost (p : ℕ) (e : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | a+1 => (p-1)*p^a*e (a+1) + cost p e a

variable {p n φ : ℕ} {F : ℤ[X]}

theorem towerLevel (hp : Nat.Prime p) (e : ℕ → ℕ)
    (hφ : (p-1)*p^n ≤ φ) :
    Level p φ (cost p e n) (tower p e n) := by
  induction n with
  | zero => rw [cost,tower]; exact Level.constant _ _ _
  | succ a ih =>
    have h : (p-1)*p^a ≤ φ :=
      le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp.pos (Nat.le_succ a))) hφ
    rw [cost,tower]
    exact ((layer_level hp h).pow _).mul (ih h)

theorem weighted_order (hp : Nat.Prime p) (e : ℕ → ℕ) (n : ℕ)
    (h : ∀ i ≤ n, (X^(p^i)-1)^e i ∣ F) :
    Level p ((p-1)*p^n) (cost p e n + e 0) F :=
  ((towerLevel hp e le_rfl).mul (.linear p _ (e 0))).of_dvd (collect hp.pos e n h)

theorem criterion {N k : ℕ} {f : Word} (hp : Nat.Prime p)
    (e j : ℕ → ℕ) (n : ℕ) (hs : Reflection.Signs N f) (ho : Reflection.Vanishes N k f)
    (h0 : e 0 ≤ k)
    (h : ∀ i < n, e (i+1)-1+p^i+j i*((p-1)*p^i) ≤ k ∧ N^e (i+1) < p^j i) :
    Level p ((p-1)*p^n) (cost p e n + e 0) (poly N f) := by
  apply weighted_order hp
  intro i hi
  cases i with
  | zero =>
    rw [pow_zero,pow_one]
    exact order_iff.mp (ho.lower h0)
  | succ i =>
    obtain ⟨hl,hu⟩ := h i hi
    rw [pow_succ' p]
    exact lower_cycle hp ⟨i,rfl⟩ hs ho hl hu

end Shortest
