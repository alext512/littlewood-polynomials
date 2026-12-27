import LocalXII.Payment

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Spec

variable {D n s k v : ℕ}

theorem second_price (large : v ≤ D) (long : 6*D^12 ≤ n) (hs : s ∈ Icc 1 D) :
    priceAt (heavy v) n D s ≤ (D:ℝ)^7 := by
  obtain ⟨pos,le⟩ := mem_Icc.mp hs
  have hd : 1 ≤ D := pos.trans le
  have good : (1:ℝ) ≤ D := by exact_mod_cast hd
  have pd : 0 < D := hd
  by_cases z : heavy v s = 0
  · have cost : cross (heavy v) D s ≤ (D:ℝ)^6 := by
      apply cross_flat (c:=1) hs
      intro t _
      rw [one_mul]
      have h := (Nat.div_eq_zero_iff.mp z).resolve_left (Nat.totient_pos.mpr pos).ne'
      exact (Nat.div_mul_le_self v t.totient).trans h.le
    exact (pay_zero hs z cost n).trans_eq (by ring)
  have size : heavy v s ≤ D := (Nat.div_le_self _ _).trans large
  have cost : cross (heavy v) D s ≤ (D:ℝ) * ((D:ℝ)^10)^(heavy v s) := by
    have hh : v ≤ 2*heavy v s*s.totient := by
      have q := Nat.div_add_mod v s.totient
      have b := Nat.mod_lt v (Nat.totient_pos.mpr pos)
      unfold heavy at *
      rw [mul_assoc, mul_comm _ s.totient]
      have h := Nat.le_mul_of_pos_right s.totient (Nat.pos_of_ne_zero z)
      omega
    refine (cross_flat (c:=2*heavy v s) (m:=heavy v) hs (fun t _ =>
      (Nat.div_mul_le_self v t.totient).trans hh)).trans_eq ?_
    rw [← pow_mul,show 5 * (2 * heavy v s) + 1 = 10*heavy v s + 1 by omega,pow_succ']
  have paid : 6*(D:ℝ)^2 * (D:ℝ)^10 ≤ n := by
    rw [mul_assoc,← pow_add]
    exact_mod_cast long
  exact (absorb hs size (by positivity) (by positivity) paid cost).trans
    (by rw [← sq]; exact pow_le_pow_right₀ good (by decide))

theorem second_offer (hk : 0 < k) (le : D₀ k ≤ D) (long : 6*D^12 ≤ n) (g : ℕ → ℕ) :
    Offer (heavy (K k)) g D n ((D:ℝ)^7) :=
  ⟨one_le_pow₀ (by exact_mod_cast (show 1 ≤ D from (K_pos hk).trans_le ((K_le_D₀ hk).trans le))),
    fun _ hs _ => second_price ((K_le_D₀ hk).trans le) long hs⟩

end Spec

end
end LocalXII
