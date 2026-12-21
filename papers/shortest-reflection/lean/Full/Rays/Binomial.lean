import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Prime.Pow

/-! The two binomial bounds for the shorter and longer jumps. -/
namespace Rays

theorem power_to_factor {p c i : ℕ} (hp : Nat.Prime p) (e : ℕ)
    (hi : 0 < i) (hs : i < p^e) (hd : p^e ∣ c*i) : p ∣ c := by
  by_contra hn
  have hc : (p^e).Coprime c := (hp.coprime_iff_not_dvd.mpr hn).pow_left e
  exact Nat.not_dvd_of_pos_of_lt hi hs (hc.dvd_of_dvd_mul_left hd)

theorem index_product {n i : ℕ} (hn : 0 < n) (hi : 0 < i) : n ∣ n.choose i * i := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  rw [← Nat.succ_mul_choose_eq]
  exact dvd_mul_right _ _

theorem one_factor {p m i : ℕ} (hp : Nat.Prime p) (hm : ∃ t : ℕ, m = p^t)
    (hi : 0 < i) (hu : i < p*m) : p ∣ (p*m).choose i := by
  obtain ⟨t,rfl⟩ := hm
  rw [← pow_succ'] at hu ⊢
  exact power_to_factor hp (t+1) hi hu (index_product (hi.trans hu) hi)

theorem two_factors {p m i : ℕ} (hp : Nat.Prime p) (hm : ∃ t : ℕ, m = p^t)
    (hi : 0 < i) (hu : i < m) : p^2 ∣ (p*m).choose i := by
  have hl : m ≤ p*m := Nat.le_mul_of_pos_left _ hp.pos
  have h := hu.trans_le hl
  have ha := index_product (hi.trans h) hi
  obtain ⟨c, hc⟩ := one_factor hp hm hi h
  rw [hc, mul_assoc] at ha
  have hd := Nat.dvd_of_mul_dvd_mul_left hp.pos ha
  obtain ⟨t,rfl⟩ := hm
  rw [hc, pow_two]
  exact Nat.mul_dvd_mul_left _ (power_to_factor hp t hi hu hd)

end Rays
