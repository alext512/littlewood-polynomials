import Arithmetic.Waves

/-! A single short shift filter. The factors for all small indices include
the relevant single and pair shifts, irrespective of how many prime
factors the discarded product has. -/
namespace Arithmetic
open Polynomial Finset
open scoped Classical
noncomputable section

def align (z : ℂ) := (‖z‖:ℂ)/z

theorem norm_align (z : ℂ) : ‖align z‖ ≤ 1 := by
  by_cases hz : z = 0
  · simp [align,hz]
  · rw [align,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hz)]

theorem mul_align (z : ℂ) : z * align z = (‖z‖:ℂ) := by
  by_cases hz : z = 0
  · simp [hz]
  exact mul_div_cancel₀ _ hz

theorem Controlled.mass {A : ℂ[X]} {d : ℕ} {S : ℝ} (h : Controlled A d S) :
    (∑ i ∈ range (d+1), ‖A.coeff i‖) ≤ S := by
  have he := h.action (fun j => align (A.coeff j)) 0 1 (fun _ _ => norm_align _)
  rw [drive_range _ _ _ (Nat.lt_succ_of_le h.degree),mul_one] at he
  simp only [zero_add,mul_align,← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs] at he
  exact (le_abs_self _).trans he

def sieve (m : ℕ) := packet 1 1 (m^28) 1

theorem sieve_control (m : ℕ) : Controlled (sieve m) (m^84) 1 := by
  by_cases hm : m = 0
  · simpa [sieve,packet,hm] using Controlled.one
  have hh := packet_control Nat.one_pos (show 1 ≤ m^28 from pow_pos (Nat.pos_of_ne_zero hm) _)
    (show IsPrimitiveRoot (1:ℂ) 1 from IsPrimitiveRoot.one) 1
  rw [show m^28*(1*(m^28*m^28)) = m^84 by ring] at hh
  exact hh

theorem sieve_at (m : ℕ) : eval 1 (sieve m) = 1 :=
  packet_at Nat.one_pos IsPrimitiveRoot.one _ _

theorem sieve_off {m d : ℕ} {z : ℂ} (hd : 0 < d) (hd' : d ≤ m^28)
    (hz : z^d = 1) (hne : z ≠ 1) : eval z (sieve m) = 0 := by
  have he := window_off (one_pow d) one_ne_zero hz hne
  rw [sieve,packet,eval_prod]
  exact prod_eq_zero (mem_Icc.mpr ⟨hd,hd'⟩) (by rw [eval_pow,one_mul,he,pow_one])

end
end Arithmetic
