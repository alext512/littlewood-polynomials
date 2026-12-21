import Rays.Reduction

/-! When a degree m + j φ(pm) is reached the coefficient obstruction
has at least j factors of p. -/
namespace Rays
open Polynomial Finset

theorem divisor_bound {p m : ℕ} (hp : Nat.Prime p) (hm : ∃ t : ℕ, m = p^t)
    (j k i : ℕ) (hk : m+j*((p-1)*m) ≤ k) (f : ℤ[X]) :
    (p:ℤ)^j ∣ slot (p*m) i (f * (X-1)^k) := by
  have hm0 : 0 < m := by
    obtain ⟨t,rfl⟩ := hm
    exact Nat.pow_pos hp.pos
  induction j using Nat.strong_induction_on generalizing k f with
  | h j ih =>
    cases j with
    | zero => rw [pow_zero]; exact one_dvd _
    | succ j =>
      obtain ⟨hq,hk'⟩ := jump hp hk
      have ht : f * (X-1)^k = (f * (X-1)^(k-p*m)) * (X-1)^(p*m) := by
        rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hq]
      rw [ht, reduce_top (Nat.mul_pos hp.pos hm0), dvd_neg]
      apply dvd_sum
      intro a ha
      obtain ⟨hl,hu⟩ := mem_Ico.mp ha
      rw [mul_assoc f, ← pow_add]
      have h1 : (p:ℤ) ∣ ((p*m).choose a : ℤ) := Int.ofNat_dvd.mpr (one_factor hp hm hl hu)
      by_cases h : m ≤ a
      · rw [pow_succ']
        exact mul_dvd_mul h1 (ih j (by omega) _ (by omega) f)
      · rcases shorter hp hk' with ht'|hz
        · have h2 : (p:ℤ)^2 ∣ ((p*m).choose a : ℤ) := by
            rw [← Nat.cast_pow]
            exact Int.ofNat_dvd.mpr (two_factors hp hm hl (by omega))
          have hx := ih (j-1) (by omega) (k-p*m+a) (by omega) f
          have hd : (p:ℤ)^(j+1) ∣ (p:ℤ)^2 * (p:ℤ)^(j-1) := by
            rw [← pow_add]
            exact pow_dvd_pow _ (by omega)
          exact hd.trans (mul_dvd_mul h2 hx)
        · rw [hz, pow_one]
          exact dvd_mul_of_dvd_left h1 _

theorem on_cycle {p m k j : ℕ} {f : ℤ[X]} (hp : Nat.Prime p)
    (hm : ∃ t : ℕ, m = p^t) (hk : m+j*((p-1)*m) ≤ k) (hf : (X-1)^k ∣ f) (i : ℕ) :
    (p:ℤ)^j ∣ slot (p*m) i f := by
  obtain ⟨g, rfl⟩ := hf
  rw [mul_comm ((X-1 : ℤ[X])^k)]
  exact divisor_bound hp hm _ _ _ hk g

theorem power_input {p m k j : ℕ} {f : ℤ[X]} (hp : Nat.Prime p)
    (hm : ∃ t : ℕ, m = p^t) (hk : m+j*((p-1)*m) ≤ k) (hf : (1-X)^k ∣ f) (i : ℕ) :
    (p:ℤ)^j ∣ slot (p*m) i f :=
  on_cycle hp hm hk (order_sign hf) i

end Rays
