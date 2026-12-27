import LocalXII.NetBound
import SignReserve.Dilation

namespace LocalXII
open Polynomial Finset
noncomputable section

namespace Sampling
open scoped Classical
variable {d n r m k j i u q b t a h v : ℕ} {p : ℂ[X]} {x y : ℝ}
variable {z w : ℂ}
theorem short_ratio (hz : z ≠ 0) (hw : 0 < orderOf w) (hw' : orderOf w ≤ d)
    (hz₁ : 0 < orderOf z) (hz₂ : orderOf z ≤ d) (ne : w ≠ z) (hq : q.Prime)
    (qd : d < q) (u : ℕ) : ShortTurn (d^2) (w^(q^u)/z^(q^u)) := by
  let k := orderOf w * orderOf z
  have hwq := hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hw (hw'.trans_lt qd))
  have hzq := hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hz₁ (hz₂.trans_lt qd))
  have cp : (q^u).Coprime k := (hwq.mul_right hzq).pow_left u
  have ret : (w/z)^k = 1 := by
    unfold k
    rw [div_pow,pow_mul,pow_orderOf_eq_one,one_pow,mul_comm (orderOf w),
        pow_mul,pow_orderOf_eq_one,one_pow,div_one]
  rw [← div_pow]
  refine ⟨?_,k,Nat.mul_pos hw hz₁,by rw [pow_two]; exact Nat.mul_le_mul hw' hz₂,?_⟩
  · intro eq
    have e := Nat.dvd_gcd (orderOf_dvd_iff_pow_eq_one.mpr eq)
      (orderOf_dvd_iff_pow_eq_one.mpr ret)
    rw [cp.gcd_eq_one,orderOf_dvd_iff_pow_eq_one,pow_one] at e
    exact ne ((div_eq_one_iff_eq hz).mp e)
  · rw [← pow_mul,mul_comm,pow_mul,ret,one_pow]

end Sampling

end
end LocalXII
