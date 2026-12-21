import Sw.Rules

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

def allowance (k : ℕ) (M : ℝ) (i : ℕ) : ℝ :=
  if i = 1 then k else M * charge i

def Over (L k : ℕ) (M E : ℝ) (μ : ℕ → ℕ) : Prop :=
  ∀ i ∈ orders L, (i:ℝ)*μ i ≤ allowance k M i + E

variable {L k q n G d : ℕ} {μ : ℕ → ℕ} {T M E : ℝ}

theorem over_one (a : Setting L k q n G T M) (r : Restriction L k q n G μ)
    (h : Over L k M E μ) (pos : 0 < E) (hd : 1 ∈ orders L)
    (eq : (μ 1:ℝ) = k + E) : False := by
  have high : (1:ℝ)*above μ L 1 ≤ (M*lg L + E)*(2*lg L) := by
    rw [← Nat.cast_one (R:=ℝ)]
    apply est_high (add_nonneg (mul_nonneg a.money (lg_pos _)) pos.le)
    intro t ht
    rw [Nat.div_one] at ht
    rw [one_mul]
    obtain ⟨l,u⟩ := mem_band.mp ht
    have e := h t (orders_mem.mpr ⟨by omega,u⟩)
    rw [allowance,if_neg l.ne'] at e
    exact e.trans (add_le_add (mul_le_mul_of_nonneg_left ((charge_le l).trans (lg_le u)) a.money) le_rfl)
  rw [one_mul] at high
  have exc : base k q 1 < μ 1 := by
    simp only [base,if_pos rfl]
    exact_mod_cast (show (k:ℝ) < μ 1 by linarith)
  have pay := spent a r hd exc
  have z : below μ 1 = 0 := by simp [below]
  rw [z,zero_add,eq] at pay
  have pc := mul_lt_mul_of_pos_right a.one
    (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) pos)
  have e := lg_pos L
  have s := mul_le_mul_of_nonneg_right a.small (sq_nonneg (lg L))
  have b := mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) e
  have c := mul_nonneg pos.le (sq_nonneg (lg L))
  linarith

theorem over_other (a : Setting L k q n G T M) (r : Restriction L k q n G μ)
    (h : Over L k M E μ) (pos : 0 < E) (hd : d ∈ orders L)
    (l : 1 < d) (eq : (d:ℝ)*μ d = M*charge d + E) :
    T*(M*charge d + E) ≤ (d:ℝ)*below μ d + (M*charge d + E)*(2*lg L) := by
  have high : (d:ℝ)*above μ L d ≤ (M*charge d + E)*(2*lg L) := by
    apply est_high (add_nonneg (mul_nonneg a.money (charge_nonneg _)) pos.le)
    intro t ht
    obtain ⟨v,u⟩ := mem_band.mp ht
    have p : 0 < d := by omega
    rw [Nat.le_div_iff_mul_le p,mul_comm] at u
    have lt : 1 < d*t := l.trans (by simpa using Nat.mul_lt_mul_of_pos_left v p)
    have e := h (d*t) (orders_mem.mpr ⟨by omega,u⟩)
    rw [allowance,if_neg lt.ne'] at e
    exact e.trans (add_le_add (mul_le_mul_of_nonneg_left
      (charge_desc l (dvd_mul_right d t) (by omega)) a.money) le_rfl)
  have exc : base k q d < μ d := by
    have pd : 0 < d := by omega
    have cost : (d:ℝ)*base k q d ≤ M*charge d := by
      rw [base,if_neg l.ne']
      split
      next hq => simpa using a.basic d (mem_band.mpr ⟨l,(orders_mem.mp hd).2⟩) hq
      next _ => simpa using mul_nonneg a.money (charge_nonneg d)
    have lt : (d:ℝ)*base k q d < d*μ d := by linarith
    exact_mod_cast lt_of_mul_lt_mul_left lt (Nat.cast_nonneg _)
  have s := mul_le_mul_of_nonneg_left (spent a r hd exc) (Nat.cast_nonneg d : (0:ℝ) ≤ d)
  rw [mul_left_comm,mul_add,eq] at s
  exact s.trans (by linarith)

end
end Shortest.Frequency
