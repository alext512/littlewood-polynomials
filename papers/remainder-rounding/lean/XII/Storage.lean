import XII.Width

/-! Bit model for the integer calculation. This is a space claim, with no bound on LP time. -/
namespace XII
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

/-- Signed magnitude. One separate sign bit accompanies these magnitude bits. -/
def magnitude (n k : ℕ) := 5 * F167.bits (rank n k) n + 8

def fits (n k : ℕ) (z : ℤ) := |z| < (2:ℤ)^magnitude n k

/-- 128 arrays of squares of side d+1 per recursion level. This also stores
the triangular binomial table, the 2d monomials, and each binary candidate. -/
def bitsAllocated (n k : ℕ) :=
  128 * ((modulus n k).natDegree+1)^2 * (Nat.clog 2 (n+1)+1) * (magnitude n k+1)

variable {n k : ℕ} {z : ℤ}

theorem Range.depth_bits (h : Range n k) : Nat.clog 2 (n+1) ≤ F167.bits (rank n k) n := by
  apply (Nat.le_pow_iff_clog_le (by decide : 1 < 2)).mp
  have := h.digit_ge
  have := h.npos
  exact le_trans (by omega) h.bits_bound

theorem Range.fits_width (h : Range n k) (hz : |z| ≤ 32*(digitBound n k:ℤ)^5) : XII.fits n k z := by
  unfold XII.fits magnitude
  rw [pow_add,mul_comm 5,pow_mul]
  have hb : (digitBound n k:ℤ) < 2 ^ F167.bits (rank n k) n := by
    have := h.digit_pos
    exact_mod_cast lt_of_lt_of_le (by omega : digitBound n k < 1000*digitBound n k) h.bits_bound
  apply hz.trans_lt
  rw [mul_comm 32]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hb.le 5)
    (by norm_num : (0:ℤ) ≤ 32)) (mul_lt_mul_of_pos_left (by norm_num) (by positivity))

theorem Range.fits_ops (h : Range n k)
    (u v w y : ℤ) (hu : |u| ≤ (digitBound n k:ℤ))
    (hv : |v| ≤ (digitBound n k:ℤ)) (hw : |w| ≤ (digitBound n k:ℤ))
    (hy : |y| ≤ (digitBound n k:ℤ)^5) (m : ℤ) (hm : |m| ≤ 2*(digitBound n k:ℤ)^3) :
    XII.fits n k u ∧ XII.fits n k (u-v) ∧ XII.fits n k (u+(v-w)) ∧
    XII.fits n k (u-(v-w)) ∧ XII.fits n k (u+y) ∧ XII.fits n k (u-(v+2*m)) := by
  have h1 : 1 ≤ (digitBound n k:ℤ) := by exact_mod_cast h.digit_pos
  have h2 := pow_le_pow_right₀ h1 (by decide : 3 ≤ 5)
  have h3 := pow_le_pow_right₀ h1 (by decide : 1 ≤ 5)
  rw [pow_one] at h3
  have ha := abs_le.mp hu
  have hb := abs_le.mp hv
  have hc := abs_le.mp hw
  have hd := abs_le.mp hm
  have he := abs_le.mp hy
  refine ⟨h.fits_width ?_,h.fits_width ?_,h.fits_width ?_,h.fits_width ?_,h.fits_width ?_,h.fits_width ?_⟩ <;>
    rw [abs_le] <;> constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2,hc.1,hc.2,hd.1,hd.2,
      he.1,he.2,h1,h2,h3]

theorem Guards.space (h : Guards n k) :
    let b : ℝ := 2048*(16*(k:ℝ)^2)*Real.log n
    (bitsAllocated n k : ℝ) ≤
      128*(16*(k:ℝ)^2+1)^2 * (b+1) * (5*b+9) := by
  dsimp only [bitsAllocated,magnitude]
  push_cast
  have hr := h.ranks.trans h.rank_le
  have hl := h.log_pos
  have hm := h.bit_width
  have ht := Nat.cast_le (α:=ℝ) |>.mpr h.depth_bits
  rw [add_assoc,show (8:ℝ)+1=9 by norm_num]
  gcongr
  · exact_mod_cast hr
  · exact ht.trans hm

end
end XII
