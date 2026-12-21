import Sw.Against
import Sw.Bern

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

variable {L k q n G d : ℕ} {μ : ℕ → ℕ} {T M : ℝ}

/-- The total multiplicity at a prime power, and elimination of mixed orders. -/
structure Cap (L k : ℕ) (M : ℝ) (μ : ℕ → ℕ) : Prop where
  constant : μ 1 = k
  bound : ∀ i ∈ band L, (i:ℝ) * μ i ≤ M*charge i

theorem limits (a : Setting L k q n G T M) (r : Restriction L k q n G μ) :
    ∀ d ∈ orders L, (d:ℝ)*μ d ≤ allowance k M d := by
  intro i hi
  by_contra! h
  let f (j : ℕ) : ℝ := (j:ℝ) * μ j - allowance k M j
  obtain ⟨d,hd,le⟩ := exists_max_image (orders L) f ⟨i,hi⟩
  let E := f d
  have pos : 0 < E := lt_of_lt_of_le (sub_pos.mpr h) (le i hi)
  have lim : Over L k M E μ := fun t ht => by
    rw [add_comm]; exact sub_le_iff_le_add.mp (le t ht)
  have eq : (d:ℝ)*μ d = allowance k M d + E := by unfold E f; ring
  by_cases one : d = 1
  · subst d
    exact over_one a r lim pos hd (by simpa [allowance] using eq)
  · have l : 1 < d := by have := (orders_mem.mp hd).1; omega
    rw [allowance,if_neg one] at eq
    by_cases z : charge d = 0
    · exact over_mixed a r lim pos hd l eq z
    · exact over_pure a r lim pos hd l eq z

theorem constrain (a : Setting L k q n G T M) (r : Restriction L k q n G μ)
    (pl : 0 < L) : Cap L k M μ := by
  have lim := limits a r
  constructor
  · have z : 1 ∈ orders L := orders_mem.mpr ⟨by decide,pl⟩
    have l := r.lower 1 z
    have u := lim 1 z
    simp [base] at l; simp [allowance] at u
    exact le_antisymm (by exact_mod_cast u) l
  · intro i hi
    have ⟨l,u⟩ := mem_band.mp hi
    simpa [allowance,l.ne'] using lim i (orders_mem.mpr ⟨by omega,u⟩)

theorem Cap.prime (a : Cap L k M μ) (hd : d ∈ band L) (pm : 0 < μ d) :
    ∃ p j : ℕ, Nat.Prime p ∧ d = p^(j+1) ∧ charge d = lg p := by
  apply charge_active (mem_band.mp hd).1
  intro z
  have u := a.bound d hd
  rw [z,mul_zero] at u
  have p := Nat.zero_lt_of_lt (mem_band.mp hd).1
  exact (not_lt.mpr u) (by positivity)

theorem log_ratio {p t : ℕ} (a : 2 ≤ p) (b : p ≤ t) :
    ((p:ℝ)-1)*lg t ≤ ((t:ℝ)-1)*lg p := by
  have x := lg_le (Shortest.monotone_base a b)
  rw [lg_pow,lg_pow,Nat.cast_sub (by omega : 1 ≤ p),
    Nat.cast_sub (by omega : 1 ≤ t),Nat.cast_one] at x
  exact x

theorem Cap.window (a : Cap L k M μ) (pm : 0 ≤ M) (hd : d ∈ band L)
    (live : 0 < μ d) {u : ℕ} (s : 2 ≤ u) (b : M*lg u < (u:ℝ)-1) : d < u := by
  by_contra! h
  have pd := Nat.zero_lt_of_lt (mem_band.mp hd).1
  have da : (d:ℝ) ≤ M*lg d := calc
    _ ≤ (d:ℝ)*μ d := by exact_mod_cast Nat.le_mul_of_pos_right d live
    _ ≤ _ := (a.bound d hd).trans
      (mul_le_mul_of_nonneg_left (charge_le (mem_band.mp hd).1) pm)
  have f : (1:ℝ) < u := by exact_mod_cast s
  have g : (1:ℝ) < d := by exact_mod_cast (mem_band.mp hd).1
  have r := mul_le_mul_of_nonneg_left (log_ratio s h) pm
  have w := mul_le_mul_of_nonneg_left da (sub_nonneg.mpr f.le)
  have t := mul_lt_mul_of_pos_left b (sub_pos.mpr g)
  linarith

end
end Shortest.Frequency
