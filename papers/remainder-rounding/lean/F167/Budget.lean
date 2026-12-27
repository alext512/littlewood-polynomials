import F167.Collision

/-! The exact ceiling in base two supplies a finite Fourier modulus and the full counting budget. -/
namespace F167
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

variable {m : ℕ → ℕ} {n D r : ℕ}

def mesh (r n : ℕ) := 2 ^ bits r n

theorem bits_spec (r n w : ℕ) :
    bits r n ≤ w ↔ 1000*n*r*capC r n ≤ 2^w :=
  (Nat.le_pow_iff_clog_le (by decide : 1 < 2)).symm

theorem modulus_le (hr : 1 ≤ r) (hn : 0 < n) :
    Fourier.modulus n r ≤ mesh r n := by
  refine le_trans ?_ ((bits_spec r n _).mp le_rfl)
  rw [Fourier.modulus,pow_succ']
  exact Nat.mul_le_mul (le_trans (by omega : 1+2*n ≤ 1000*n)
    (Nat.le_mul_of_pos_right _ hr)) (cap_dominates hr n)

theorem one_amp (m : ℕ → ℕ) (n D : ℕ) : 1 ≤ amplitude m n D :=
  le_max' _ _ (mem_insert_self _ _)

theorem le_amp {s : ℕ} (hs : s ∈ Icc 1 D) (m : ℕ → ℕ) (n : ℕ) :
    priceAt m n D s ≤ amplitude m n D :=
  le_max' _ _ (mem_insert_of_mem (mem_image_of_mem _ hs))

namespace Guard
variable (h : Guard m n D)
include h

theorem dp : 0 < D := by have := h.two; omega
theorem dr : (1:ℝ) ≤ D := by exact_mod_cast h.dp
theorem nr : 0 < (n:ℝ) := by
  have hh : 0 < 18*D^7 := by have := h.dp; positivity
  exact_mod_cast hh.trans_le h.long

theorem np : 0 < n := by exact_mod_cast h.nr

theorem bits_pos : 0 < bits (rankB m) n := by
  apply Nat.clog_pos (by decide)
  have hv := Nat.le_mul_of_pos_right (1000*n*rankB m) (cap_pos h.positive n)
  have ht := Nat.le_mul_of_pos_right (1000*n) h.positive
  have := h.np
  omega

theorem E_one : 1 ≤ energy (rankB m) n := by
  have hr : (1:ℝ) ≤ rankB m := by exact_mod_cast h.positive
  have hb : (1:ℝ) ≤ bits (rankB m) n := by exact_mod_cast h.bits_pos
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hr) hb

theorem E_pos : 0 < energy (rankB m) n := zero_lt_one.trans_le h.E_one

theorem L_two : 2 ≤ mesh (rankB m) n := by
  simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2) h.bits_pos

omit h in
theorem entropy :
    (rankB m:ℝ) * Real.log (mesh (rankB m) n) ≤ energy (rankB m) n := by
  rw [mesh,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,energy]
  have hL : Real.log 2 ≤ 100 := by linarith [Real.log_two_lt_d9]
  linarith only [mul_le_mul_of_nonneg_left hL
    (show (0:ℝ) ≤ rankB m * (bits (rankB m) n:ℝ) by positivity)]

theorem budget :
    Fourier.Budget n (base m) (mesh (rankB m) n) (energy (rankB m) n) := by
  refine ⟨h.L_two,h.positive,?_,h.E_one,entropy⟩
  intro t
  exact (Fourier.plain_columns h.monic h.unit_roots n t).trans_le
    (by exact_mod_cast modulus_le h.positive h.np)

theorem delta_pos : 0 < delta m n D := by
  have := h.E_pos
  have := h.dp
  have := h.np
  have := one_amp m n D
  unfold delta
  positivity

theorem delta_mul :
    n * delta m n D = 2^32 * (D:ℝ)^13 * amplitude m n D ^ 2 * energy (rankB m) n ^ 3 :=
  mul_div_cancel₀ _ h.nr.ne'

theorem allowance : 64 * energy (rankB m) n ≤ n * delta m n D := by
  rw [h.delta_mul]
  have hu : (64:ℝ) ≤ 2^32 * (D:ℝ)^13 * amplitude m n D ^ 2 :=
    le_trans (by norm_num : (64:ℝ) ≤ 2^32)
      ((le_mul_of_one_le_right (by positivity) (one_le_pow₀ h.dr)).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (one_amp _ _ _))))
  exact mul_le_mul hu (le_self_pow₀ h.E_one (by decide : (3:ℕ) ≠ 0)) h.E_pos.le
    ((by norm_num : (0:ℝ) ≤ 64).trans hu)

end Guard

end
end F167
