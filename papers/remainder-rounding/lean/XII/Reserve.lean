import XII.GridData

/-! The actual published spacing leaves a common period and enough powers of two for the odd lift. -/
namespace XII
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

def reservedBase (P Q d : ℕ) := d.minFac = 2 ∨ d.minFac = P.minFac ∨ d.minFac = Q.minFac
def initialOrder (P Q L d : ℕ) := d ≤ L ∨ IsPrimePow d ∧ reservedBase P Q d
def coreLength (P Q r : ℕ) :=
  commonMultiple (horizon r) * wheel P Q ^ (4 * Nat.clog 2 (2*demand Q r))
def reserve (k : ℕ) := 6 * Nat.clog 2 (2*k)

variable {P Q r n k d L : ℕ}

theorem two_wheel (P Q : ℕ) : 2 ∣ wheel P Q :=
  dvd_mul_of_dvd_left (dvd_mul_right _ _) _

theorem reserved_wheel (hd : reservedBase P Q d) : d.minFac ∣ wheel P Q := by
  rcases hd with h|h|h
  · rw [h]; exact two_wheel _ _
  · rw [h]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  rw [h]; exact dvd_mul_left _ _

theorem base_power_dvd (hk : 0 < k) (hd : IsPrimePow d) (hu : d ≤ 4*k)
    {w : ℕ} (hw : d.minFac ∣ w) : d ∣ w^(4 * Nat.clog 2 (2*k)) := by
  obtain ⟨p,i,hp,rfl⟩ := power_cases hd
  rw [minFac_pow_succ hp] at hw
  have he : 4*k ≤ (2*k)^4 := by
    refine le_trans ?_ (Nat.pow_le_pow_right (by omega : 0 < 2*k) (by decide : 2 ≤ 4))
    nlinarith
  have hl : 2^(i+1) ≤ 2^(4*Nat.clog 2 (2*k)) := by
    rw [mul_comm 4,pow_mul]
    exact (Nat.pow_le_pow_left hp.two_le (i+1)).trans
      ((hu.trans he).trans (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _))
  exact dvd_trans (pow_dvd_pow p ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hl))
    (pow_dvd_pow_of_dvd hw _)

theorem reserve_bound (hk : 0 < k) : 16*k^2 < 2^reserve k := by
  rw [reserve,mul_comm 6,pow_mul]
  have ht := Nat.pow_le_pow_right hk (by decide : 2 ≤ 6)
  have he : 16*k^2 < (2*k)^6 := by
    rw [mul_pow]
    have := pow_pos hk 2
    norm_num
    omega
  exact he.trans_le (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _)

theorem core_pos (P Q r : ℕ) : 0 < coreLength P Q r :=
  Nat.mul_pos (common_pos _) (pow_pos (wheel_pos _ _) _)

theorem core_grid (P Q r : ℕ) :
    coreLength P Q r * 2^reserve (demand Q r) ∣ sites P Q r := by
  apply dvd_trans _ (grid_spec P Q r).2.2.1
  unfold coreLength spacing
  rw [extraPower,show (10:ℕ)=4+6 by decide,add_mul,pow_add,mul_assoc]
  exact mul_dvd_mul_left _ (mul_dvd_mul_left _ (pow_dvd_pow_of_dvd (two_wheel P Q) _))

theorem core_order (hk : 0 < demand Q r) (hu : d ≤ 4*demand Q r)
    (hi : initialOrder P Q (horizon r) d) (hd : 0 < d) :
    d ∣ coreLength P Q r := by
  rcases hi with h|⟨hp,hr⟩
  · exact dvd_mul_of_dvd_left (common_dvd (mem_Icc.mpr ⟨hd,h⟩)) _
  exact dvd_mul_of_dvd_right (base_power_dvd hk hp hu (reserved_wheel hr)) _

theorem grid_even (P : ℕ) (hk : 0 < demand Q r) : Even (sites P Q r) := by
  have hh : 2 ∣ coreLength P Q r :=
    core_order hk (by omega) (Or.inr ⟨Nat.prime_two.isPrimePow,Or.inl rfl⟩) (by decide)
  exact even_iff_two_dvd.mpr ((dvd_mul_of_dvd_left hh _).trans (core_grid _ _ _))

/-- The arithmetic content of the grid used in the parity and frequency steps. -/
structure Reserved (P Q r n k L : ℕ) : Prop where
  core : ∃ m : ℕ, 0 < m ∧ m * 2^reserve k ∣ n ∧
    ∀ d ∈ Icc 1 (4*k), initialOrder P Q L d → d ∣ m
  order : 0 < k
  parameter : 0 < r

theorem Family.reserve_grid (h : Family P Q) (hr : 0 < r) :
    Reserved P Q r (sites P Q r) (demand Q r) (horizon r) := by
  have hk := (pow_pos hr 3).trans_le (h.k_lower r)
  exact ⟨⟨_,core_pos _ _ _,core_grid P Q r,fun _ hd hi =>
    core_order hk (mem_Icc.mp hd).2 hi (mem_Icc.mp hd).1⟩,hk,hr⟩

theorem Reserved.dvd (h : Reserved P Q r n k L) (hd : d ∈ Icc 1 (4*k))
    (hi : initialOrder P Q L d) : d ∣ n := by
  obtain ⟨m,_,hg,he⟩ := h.core
  exact (dvd_mul_of_dvd_left (he _ hd hi) _).trans hg

end
end XII
