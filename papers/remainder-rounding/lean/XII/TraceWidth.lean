import XII.Trace

/-! Uniform signed encoding for reachable scalar entries of every bounded candidate. -/
namespace XII.Binary
open Finset Filter Polynomial Arithmetic
open scoped Topology
section

variable {n k : ℕ} {a : Bool} {R : ℤ[X]} {z : ℤ}

theorem Entry.width (h : Guards n k) (hr : Size (digitBound n k) R)
    (e : Entry n k a R z) : fits n k z := by
  have hb : 1 ≤ (digitBound n k:ℤ) := by exact_mod_cast h.digit_pos
  have sm {x : ℤ} (hx : |x| ≤ (digitBound n k:ℤ)) : fits n k x :=
    input_fits h.toRange (by omega)
  induction e with
  | control x hx =>
    have ht := pow_le_pow_right₀ hb (by decide : 1 ≤ 5)
    rw [pow_one] at ht
    have := h.digit_ge
    exact h.fits_width (by omega)
  | modulusCell i => exact sm (h.size_F_digit i)
  | input i => exact sm (hr i)
  | choose j i hj =>
    apply sm
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast h.choose_size (hj.trans h.ranks) i
  | base m j i hm hj =>
    rw [extend_spec h.monic m hj]
    exact sm (h.coord_digit (by have := h.mod_room; omega) i)
  | short m i hm S hs => exact (short_fits h i hm S hs).1
  | register j b i hj hh s =>
    dsimp only
    rw [power_spec h.toRange b hh]
    split
    · exact sm ((h.register_size hj).1 i)
    exact sm ((h.register_size hj).2 i)
  | factors j m i l hj hm s =>
    simp only [table_spec h.toRange,encode]
    apply scalar_fits h.toRange
    rw [abs_mul]
    have hu := (h.register_size hj).1 i
    have hv : |if s then (registers (modulus n k) m).1.coeff l
        else (registers (modulus n k) m).2.coeff l| ≤ (digitBound n k:ℤ) := by
      split
      · exact (h.register_size hm).1 l
      exact (h.register_size hm).2 l
    refine le_trans (mul_le_mul hu hv (abs_nonneg _) (by positivity)) ?_
    rw [← sq]
    have he := pow_le_pow_right₀ hb (by decide : 2 ≤ 5)
    have := sq_nonneg (digitBound n k:ℤ)
    omega
  | product j m i hj hm s S hs =>
    dsimp only
    split
    · exact (join_fits h hj hm i S hs).1
    exact (join_fits h hj hm i S hs).2.1
  | added j m i hj hm S hs => exact (join_fits h hj hm i S hs).2.2
  | delta i =>
    simp only [table_spec h.toRange,encode]
    exact input_fits h.toRange ((abs_sub _ _).trans
      ((add_le_add ((h.register_size (le_refl n)).2 i)
        ((h.register_size (independent_le n a)).2 i)).trans_eq (two_mul _).symm))
  | centerCell i =>
    rw [origin_spec h]
    exact sm (center_size h a i)
  | col j i hj =>
    exact input_fits h.toRange ((h.col_size hj a i).trans (by
      gcongr; exact_mod_cast Nat.le_mul_of_pos_left (capCol n k) h.npos))
  | binomial i S hs =>
    exact linear_fits h.toRange (h.arithmetic_width hr (fun _ => false) i a S hs).1
  | mirror i S hs =>
    exact linear_fits h.toRange (h.arithmetic_width hr (fun _ => false) i a S hs).2.1
  | rhs i s =>
    dsimp only
    split
    · exact (rhs_width h a hr i).1
    exact (rhs_width h a hr i).2
  | negate _ he => simpa only [fits,abs_neg] using he

end
end XII.Binary
