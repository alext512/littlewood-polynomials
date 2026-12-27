import SignReserve.Main

namespace LocalXII
open Polynomial Finset SignReserve
noncomputable section

/-- Part D (11) in a single block. -/
structure WindowOK (d q m : ℕ) (δ : ℝ) : Prop where
  size : N d + 1 ≤ m
  pay : 1000*(d:ℝ)^3*(J d q m+10) ≤ m*δ
  room : 10*d^2 ≤ m

structure Params (d q : ℕ) (δ : ℝ) : Prop where
  dpos : 0 < d
  prime : q.Prime
  large : d < q
  upper : q ≤ 2*d
  pos : 0 < δ
  cap : δ ≤ 1

variable {d q m r b : ℕ} {δ : ℝ}

theorem Params.dom (p : Params d q δ) :
    (d:ℝ)^2 ≤ (d:ℝ)^3 := by
  rw [pow_succ _ 2]
  exact le_mul_of_one_le_right (sq_nonneg _) (by exact_mod_cast p.dpos)

theorem WindowOK.long (w : WindowOK d q m δ) (p : Params d q δ) (few : b ≤ 4) :
    16*d^2*(J d q m + b + 1) ≤ m := by
  have cmp : (b:ℝ) ≤ 4 := by exact_mod_cast few
  have sz : (16:ℝ)*d^2*((J d q m:ℝ)+b+1) ≤ m := by
    calc
      _ ≤ 16*(d:ℝ)^3*((J d q m:ℝ)+10) :=
        mul_le_mul (mul_le_mul_of_nonneg_left p.dom (by norm_num)) (by linarith)
          (by positivity) (by positivity)
      _ ≤ 1000*(d:ℝ)^3*(J d q m+10) := by
        gcongr
        norm_num
      _ ≤ _ := w.pay.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) p.cap)
  exact_mod_cast sz

theorem WindowOK.allow (w : WindowOK d q m δ) (p : Params d q δ)
    (rank : r ≤ d) (few : b ≤ 4) :
    1-3*δ/4 + 8*(r:ℝ)*d^2/m ≤ allowance d m (J d q m) b := by
  have pm : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by have := w.size; omega)
  have cmp : (b:ℝ) ≤ 4 := by exact_mod_cast few
  have er : (r:ℝ) * d^2 ≤ (d:ℝ)^3 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast rank : (r:ℝ) ≤ d) (sq_nonneg _)).trans
      (by exact le_of_eq (by ring))
  have bnd : (d:ℝ)^2*(J d q m+2*(b:ℝ)) ≤ (d:ℝ)^3*((J d q m:ℝ)+8) :=
    mul_le_mul p.dom (by linarith) (by positivity) (by positivity)
  unfold allowance
  apply (mul_le_mul_iff_of_pos_right pm).mp
  rw [add_mul,sub_mul,sub_mul,div_mul_cancel₀ _ pm.ne',div_mul_cancel₀ _ pm.ne']
  nlinarith [w.pay,show 0 ≤ (d:ℝ)^3*(J d q m:ℝ) by positivity,show 0 ≤ (d:ℝ)^3 by positivity]

end
end LocalXII
