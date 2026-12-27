import LocalXII.BoxBill
import LocalXII.RunD

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Inner
open XII SignReserve Filter
open scoped Classical
variable {n k d s : ℕ} {A δ : ℝ} {H : ℤ[X]} {W : ℝ[X]} {L G : ℤ[X]}

open Cost Resources Direct

/-- A passing real box bounds the encoded remainder itself. -/
theorem short_test {P : ℤ[X]} {D : ℕ} {u : ℕ → ℤ} {v : ℕ → ℝ} {mode : Option ℤ}
    (hn : 0 < n) (c : Circle D P) (s : Slack P n u v mode δ) :
    Bits (mapBits D n) (pack n u %ₘ P) := by
  have sm : Height 0 (pack n v) := by
    intro j
    rw [Compression.site,pow_zero]
    split
    next hj => exact (s.cap j hj).trans (sub_le_self _ s.pos.le)
    · simp
  have x := sm.rem c (pack_width hn v).le
  rw [zero_add,modByMonic_eq_of_dvd_sub (c.monic.map toReal) s.align] at x
  rw [Cost.Bits,Polynomial.map_modByMonic toReal c.monic]
  exact x

theorem encoded (hn : 0 < n) (h : paid A n k ≤ n) :
    Full.Form (n-paid A n k) n (mapBits (length k) n) (allowance A n k) := by
  have t : 2*n ≤ 2^Spec.digits n := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le
  have a : n ≤ 2^mapBits (length k) n :=
    (show n ≤ 2*n by omega).trans (t.trans (Nat.pow_le_pow_right (by decide)
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))))
  refine ⟨hn,(Nat.sub_le _ _).trans a,a,?_⟩
  rw [allowance,Nat.cast_sub h,sub_div,div_self (by positivity)]

theorem input_size (h : Mild n k A) (room : paid A n k ≤ n) :
    length k + n + mapBits (length k) n + 2 ≤ (n+2)^3 := by
  have hk := h.pos
  have hn := h.npos
  have pos := allowance_pos A hn hk
  have le := allowance_one hn room
  have lg := log_lower pos le
  have ge := (offer_all (XII.copies n k) (fun _ => 0) (length k) n).one
  have hd := length_two hk
  have bound : (↑(0:ℕ):ℝ) ≤
      4*(supportBase (length k):ℝ)^80*logSlack (allowance A n k)/allowance A n k := by
    have : 0 ≤ logSlack (allowance A n k) := by linarith
    simp only [Nat.cast_zero]
    positivity
  have top := (poly_guards hd le_rfl pos le ge bound (paid_size h)).1
  have sz : length k ≤ n := by
    have := Nat.le_self_pow (by decide : 7 ≠ 0) (length k)
    omega
  unfold mapBits
  have r := Nat.mul_le_mul (Nat.add_le_add_right sz 1) (Spec.digits_le hn)
  nlinarith [Nat.zero_le (n^3)]

end Inner

end
end LocalXII
