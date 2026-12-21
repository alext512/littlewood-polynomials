import Sw.Over

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

variable {L k q n G d : ℕ} {μ : ℕ → ℕ} {T M E : ℝ}

theorem over_minor (h : Over L k M E μ) (hd : d ∈ orders L) (l : 1 < d)
    {Y : ℝ} (y : E ≤ Y)
    (test : ∀ e : ℕ, 1 < e → e ∣ d → e < d → M*charge e + E ≤ Y) :
    (d:ℝ)*below μ d ≤ 2*Y*lg d + 2*k*charge d := by
  obtain ⟨p,u⟩ := orders_mem.mp hd
  refine est_low l ?_ ?_
  · intro e a b c
    have e' := h e (orders_mem.mpr ⟨by omega,c.le.trans u⟩)
    rw [allowance,if_neg a.ne'] at e'
    exact e'.trans (test e a b c)
  · have m := h 1 (orders_mem.mpr ⟨by decide,p.trans_le u⟩)
    simp [allowance] at m
    linarith

theorem over_pure (a : Setting L k q n G T M) (r : Restriction L k q n G μ)
    (h : Over L k M E μ) (pos : 0 < E) (hd : d ∈ orders L)
    (l : 1 < d) (eq : (d:ℝ)*μ d = M*charge d + E) (nz : charge d ≠ 0) : False := by
  have b := over_other a r h pos hd l eq
  have c := charge_nonneg d
  have v := mul_nonneg a.money c
  have t := over_minor h hd l (show E ≤ M*charge d + E by linarith)
    (fun e he div _ => by rw [charge_factor he div nz (orders_mem.mp hd).1])
  have s := mul_le_mul_of_nonneg_left (lg_le (orders_mem.mp hd).2)
    (show (0:ℝ) ≤ 2*(M*charge d+E) by linarith)
  have f := mul_le_mul_of_nonneg_right a.power c
  have u := mul_lt_mul_of_pos_right (show 4*lg L < T by linarith [a.money,a.mixed]) pos
  linarith

theorem over_mixed (a : Setting L k q n G T M) (r : Restriction L k q n G μ)
    (h : Over L k M E μ) (pos : 0 < E) (hd : d ∈ orders L)
    (l : 1 < d) (eq : (d:ℝ)*μ d = M*charge d + E) (z : charge d = 0) : False := by
  have b := over_other a r h pos hd l eq
  have one : 1 ≤ lg d := by rw [← lg_two]; exact lg_le l
  have t := over_minor h hd l (show E ≤ M*(lg d-1)+E by
    linarith [mul_nonneg a.money (sub_nonneg.mpr one)]) (by
      intro e he div lt
      have u : 2*e ≤ d := by
        have m := Nat.mul_le_mul_right e (large_quot div (orders_mem.mp hd).1 lt.ne)
        rwa [mul_comm (d/e),Nat.mul_div_cancel' div] at m
      have c := lg_le u
      rw [lg_mul (by decide) (by omega),lg_two] at c
      exact add_le_add (mul_le_mul_of_nonneg_left (by linarith [charge_le he]) a.money) le_rfl)
  rw [z,mul_zero,zero_add] at eq b
  rw [z,mul_zero,add_zero] at t
  have f := mul_le_mul_of_nonneg_left (log_area d l) a.money
  have p : 0 < μ d := Nat.pos_of_ne_zero (fun g => by
    rw [g,Nat.cast_zero,mul_zero] at eq; exact pos.ne eq)
  have s : (d:ℝ) ≤ E := by
    rw [← eq]; exact_mod_cast Nat.le_mul_of_pos_right d p
  have u := mul_lt_mul_of_pos_right a.mixed pos
  linarith [mul_le_mul_of_nonneg_left s a.money,
    mul_le_mul_of_nonneg_left (lg_le (orders_mem.mp hd).2) pos.le]

end
end Shortest.Frequency
