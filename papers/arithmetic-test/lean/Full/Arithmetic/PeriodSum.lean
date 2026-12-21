import Arithmetic.Grid

/-! Sums over one period, including bounds for functions repeating
many times across the residue grid. -/
namespace Arithmetic
open Finset
noncomputable section

variable {J L M : ℕ} {R : Type}

theorem repeats {f : ℕ → R} (h : Function.Periodic f L) (hd : L ∣ J) :
    Function.Periodic f J := by
  obtain ⟨d,rfl⟩ := hd
  rw [mul_comm]
  exact h.nat_mul d

theorem period_sum [AddCommGroup R] {f : ℕ → R} (h : Function.Periodic f J) (d : ℕ) :
    ∑ j ∈ range J, f (j+d) = ∑ j ∈ range J, f j := by
  have he := sum_range_add f J d
  rw [add_comm J,sum_range_add f d J] at he
  simp only [add_comm J,show ∀ x, f (x+J) = f x from h,add_comm d] at he
  exact add_left_cancel (he.trans (add_comm _ _))

theorem period_mod {f : ℕ → R} (h : Function.Periodic f J) (j : ℕ) : f (j%J) = f j := by
  have hh := repeats h (dvd_mul_right J (j/J)) (j%J)
  rw [Nat.mod_add_div] at hh
  exact hh.symm

theorem period_cap {f : ℕ → ℝ} (h : Function.Periodic f L) (hl : L ∣ J) (hj : 0 < J)
    (hf : ∀ i, 0 ≤ f i) (j : ℕ) :
    (J:ℝ) * f j ≤ L * ∑ i ∈ range J, f i := by
  have hp := Nat.pos_of_dvd_of_pos hl hj
  have hx : f j ≤ ∑ i ∈ range L, f i := by
    rw [← period_mod h j]
    exact single_le_sum (fun i _ => hf i) (mem_range.mpr (Nat.mod_lt _ hp))
  obtain ⟨d,rfl⟩ := hl
  have he : ∑ i ∈ range (L*d), f i = (d:ℝ) * ∑ i ∈ range L, f i := by
    rw [mul_comm,← grid_flat,gridSum]
    have hh (i : ℕ) : ∑ j ∈ range L, f (i*L+j) = ∑ j ∈ range L, f j :=
      sum_congr rfl fun j _ => by rw [add_comm]; exact h.nat_mul i j
    simp only [hh,sum_const,card_range,nsmul_eq_mul]
  rw [he,Nat.cast_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _))
    (Nat.cast_nonneg _)

theorem period_sum_iff {f g : ℕ → ℝ} (hf : Function.Periodic f J)
    (hg : Function.Periodic g L) (hl : L ∣ J) (d : ℕ) :
    ∑ j ∈ range J, f (j+d*L)*g j = ∑ j ∈ range J, f j*g j := by
  have h := period_sum (hf.mul (repeats hg hl)) (d*L)
  simpa only [Pi.mul_apply,repeats hg (dvd_mul_left L d) _] using h

end
end Arithmetic
