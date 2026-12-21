import Sw.Weighted

/-! A class of size at most a strict common divisor must be balanced.
Two adjacent capacities of different parity then exclude a partial cycle. -/
namespace Shortest
open Reflection

variable {n d i k p m j : ℕ} {f : Word}

theorem size_split (n : ℕ) (hd : 0 < d) (hi : i < d) :
    Rays.size n d i = n/d + if i < n%d then 1 else 0 := by
  apply (Rays.size_iff hd hi).mpr
  rw [Nat.mul_add]
  have hl := Nat.mod_lt n hd
  have he := Nat.mod_add_div n d
  split
  · rw [mul_one]
    omega
  · rw [mul_zero]
    omega

theorem balanced_multiple (hd : 0 < d) (s : Signs n f)
    (hz : ∀ i < d, row n f 0 d i = 0) : d ∣ n := by
  have he (i : ℕ) (hi : i < d) :
      (n/d + if i < n%d then 1 else 0)%2 = 0 := by
    have H := (row_capacity s hd hi).2.2
    rw [size_split n hd hi,hz _ hi] at H
    omega
  apply Nat.dvd_of_mod_eq_zero
  by_contra hn
  have a := he 0 hd
  have b := he (n%d) (Nat.mod_lt n hd)
  rw [if_pos (Nat.pos_of_ne_zero hn)] at a
  rw [if_neg (lt_irrefl _)] at b
  omega

theorem cap_forces (hp : Nat.Prime p) (hm : ∃ t, m = p^t)
    (s : Signs n f) (h : Vanishes n k f)
    (size : m + j*((p-1)*m) ≤ k) (cap : n/(p*m)+1 < p^j) :
    (∀ i < p*m, row n f 0 (p*m) i = 0) ∧ p*m ∣ n := by
  have hd : 0 < p*m := by
    obtain ⟨t,rfl⟩ := hm
    exact Nat.mul_pos hp.pos (Nat.pow_pos hp.pos)
  have hz (i : ℕ) (hi : i < p*m) : row n f 0 (p*m) i = 0 := by
    have dvd := row_dvd hp hm h (b:=0) (j:=j) (by omega) i
    have hl := row_capacity s hd hi
    rw [size_split n hd hi] at hl
    have hu : (n/(p*m):ℕ)+1 < (p:ℤ)^j := by exact_mod_cast cap
    by_contra hn
    have le := Int.le_of_dvd (abs_pos.mpr hn) ((dvd_abs _ _).mpr dvd)
    obtain ⟨hl,hh,_⟩ := hl
    rw [abs_eq_max_neg] at le
    have lim : (if i < n%(p*m) then (1:ℕ) else 0) ≤ 1 := by split <;> omega
    omega
  exact ⟨hz, balanced_multiple hd s hz⟩

end Shortest
