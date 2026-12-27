import XII.Guards

/-! A polynomial stopping bound for the actual least successful dyadic search. -/
namespace XII
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

variable {n k x : ℕ}

theorem dyadic_lt (hx : 2 ≤ x) : 2^Nat.clog 2 x < 2*x := by
  have hh := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hx
  have hv := Nat.clog_pos (by decide : 1 < 2) hx
  calc _
      = 2*2^(Nat.clog 2 x).pred := by rw [← pow_succ',← Nat.succ_eq_add_one,Nat.succ_pred_eq_of_pos hv]
    _ < _ := Nat.mul_lt_mul_of_pos_left hh (by decide)

theorem Range.D_le (h : Range n k) : lengthD n k ≤ (2*k)^24 := by
  let r := F167.rankB (raised n k)
  let z := (4+(1+r+2*r))*r
  let x := 2*z+4*k+r+4
  let j := Nat.clog 2 x
  have hk := h.pos
  have hx : 2 ≤ x := by unfold x; omega
  have hj : x ≤ 2^j := Nat.le_pow_clog (by decide) _
  have ht : 2^j ≤ 2^(2*j) := Nat.pow_le_pow_right (by decide) (by omega)
  have he := hj.trans ht
  have hd : 2 ≤ 2^(2*j) := hx.trans he
  have hr : r ≤ 2^(2*j) := by unfold x at he; omega
  have hv : F167.Fits (raised n k) (2^(2*j)) := by
    refine ⟨hd,hr,fun t htt => h.support t ?_,?_⟩
    · unfold x at he
      omega
    refine (F167.code_size hd h.rank_pos hr).trans_lt ?_
    change (2^(2*j))^z < _
    rw [← pow_mul]
    apply Nat.pow_lt_pow_right (by decide)
    rw [show 2*j*z = j*(2*z) by ring,two_mul j,pow_add]
    exact (Nat.mul_le_mul_left j (by unfold x at hj; omega : 2*z ≤ 2^j)).trans_lt
      (Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (by positivity))
  refine ((F167.firstD_spec ⟨_,h.support⟩ h.rank_pos).2.2 _ hv).trans ?_
  have h1 : 16*k^2 ≤ 16*k^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk (by decide))
  have h2 := Nat.le_self_pow (by decide : 4 ≠ 0) k
  have hr' : r ≤ 16*k^2 := h.rank_le
  have hz : z ≤ 848*k^4 := by
    unfold z
    have hh := Nat.mul_le_mul (show 4+(1+r+2*r) ≤ 5+48*k^2 by omega) hr'
    nlinarith
  have hua : x ≤ 2048*k^4 := by unfold x; omega
  have hub : 2^j ≤ (2*k)^12 := by
    refine (dyadic_lt hx).le.trans ?_
    rw [mul_pow]
    have := Nat.pow_le_pow_right hk (by decide : 4 ≤ 12)
    norm_num
    omega
  rw [mul_comm 2 j,pow_mul,show (24:ℕ) = 12*2 by decide,pow_mul (2*k)]
  exact Nat.pow_le_pow_left hub 2

theorem Range.log_D (h : Range n k) : Real.log (lengthD n k) ≤ 24*level k := by
  have hu : 0 < lengthD n k := lt_of_lt_of_le (by decide) h.fits.two
  have he : (lengthD n k:ℝ) ≤ (2*(k:ℝ))^24 := by exact_mod_cast h.D_le
  have hh := Real.log_le_log (by positivity) he
  rwa [Real.log_pow,Nat.cast_ofNat] at hh

end
end XII
