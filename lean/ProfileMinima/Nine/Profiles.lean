import Nine.Bottleneck

namespace Nine
open Finset

/-! Witnesses for the other three residues. The zero residue uses
zero. Both residues 3 and 6 have the same centered parities. -/

variable {g : ℕ} {r : Remainder} {d : Fin 9} {x : Vec}

def small (r : Remainder) : Vec :=
  ![-1-sgn r,0,-sgn r,1,1,sgn r,sgn r,-1,0]

def multiple (r : Remainder) : ℤ := if r.val ≤ 1 then 3 else 9
def cap (r : Remainder) := multiple r * height r

def low (g : ℕ) (r : Remainder) (d : Fin 9) : Vec :=
  if d = 0 then 0 else power g • (multiple r • small r)

theorem low_flat (r : Remainder) : Flat (small r) := by
  rw [flat_iff]
  fin_cases r <;> decide

theorem low_cyclic (g : ℕ) (r : Remainder) (d : Fin 9) :
    Cyclic (order g r) (low g r d) := by
  unfold low
  split
  · exact cyclic_zero _
  · apply scale_layer
    unfold multiple
    split
    · have l : Layer 6 ((3:ℤ) • small r) :=
        (layer_many 1 0 _).mpr ⟨small r,⟨small r,low_flat r,rfl⟩,rfl⟩
      exact l.less (by omega)
    · have l : Layer 12 ((9:ℤ) • small r) :=
        (layer_many 2 0 _).mpr ⟨small r,⟨small r,low_flat r,rfl⟩,rfl⟩
      exact l.less (by omega)

theorem low_mirror (g : ℕ) (r : Remainder) (d : Fin 9) : Mirror r (low g r d) := by
  have t : ∀ r i, small r (-i) = sgn r * small r i := by decide +kernel
  intro i
  unfold low
  split
  · simp
  · simp only [Pi.smul_apply,smul_eq_mul,t r i]
    ring

theorem low_profile (g : ℕ) (r : Remainder) (k : d = 0 ∨ d = 3 ∨ d = 6) :
    Profile g r d (low g r d) := by
  have u : ∀ i, wanted 0 i = 0 := by decide +kernel
  have v : ∀ r i, (multiple r*small r i)%2 = wanted 3 i ∧ (multiple r*small r i)%2 = wanted 6 i := by
    decide +kernel
  refine ⟨low_cyclic _ _ _,fun i => ?_⟩
  rcases k with rfl|rfl|rfl
  · simp [low,u]
  · simp only [low,if_neg (by decide : (3:Fin 9) ≠ 0),Pi.smul_apply,smul_eq_mul,
      power,odd_mul (three_odd _)]
    exact (v r i).1
  · simp only [low,if_neg (by decide : (6:Fin 9) ≠ 0),Pi.smul_apply,smul_eq_mul,
      power,odd_mul (three_odd _)]
    exact (v r i).2

theorem low_peak (g : ℕ) (r : Remainder) (d : Fin 9) : peak (low g r d) ≤ power g * cap r := by
  have s : ∀ r i, |multiple r*small r i| ≤ cap r := by decide +kernel
  rw [peak_le]
  intro i
  unfold low
  split
  · simp only [Pi.zero_apply,abs_zero]
    exact mul_nonneg (power_pos g).le (by fin_cases r <;> decide)
  · rw [Pi.smul_apply,smul_eq_mul,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (power_pos g)]
    exact mul_le_mul_of_nonneg_left (s r i) (power_pos _).le

theorem mass_first (x : Vec) : mass x ≤ first x := by
  have a := le_peak x 0
  have b := le_peak x 1
  have c := le_peak x 2
  have d := le_peak x 3
  have e := le_peak x 4
  have f := le_peak x 5
  have g := le_peak x 6
  have h := le_peak x 7
  have i := le_peak x 8
  rw [first,mass_parts,central,rightSide,leftSide]
  omega

theorem low_costs (g : ℕ) (r : Remainder) (d : Fin 9) :
    first (low g r d) ≤ firstValue g r 0 ∧
    (relevant r → mass (low g r d) ≤ massValue g r 0) := by
  have a := low_peak g r d
  have l := initial_unit g r
  constructor
  · have p : cap r ≤ unitCost 0 r * height r := by fin_cases r <;> decide
    have q := p.trans (mul_le_mul_of_nonneg_right l (by fin_cases r <;> decide))
    have z := a.trans (mul_le_mul_of_nonneg_left q (power_pos g).le)
    rw [← mul_assoc,← scale] at z
    rw [first,firstValue,mul_zero,add_zero]
    omega
  · intro h
    have p : 9 * cap r ≤ 6 * unitCost 0 r := by rcases h with rfl|rfl <;> decide
    have q : 9 * cap r ≤ 6 * unitCost g r := by omega
    rw [massValue,mul_zero,add_zero]
    calc
      _ ≤ first (low g r d) := mass_first _
      _ ≤ 9 * (power g * cap r) := by unfold first; omega
      _ = power g * (9 * cap r) := by ring
      _ ≤ power g * (6 * unitCost g r) := mul_le_mul_of_nonneg_left q (power_pos _).le
      _ = _ := by unfold scale; ring

theorem columns (d : Fin 9) :
    (d = 0 ∨ d = 3 ∨ d = 6) ∨ ∃ c, member c d := by
  have : ∀ d : Fin 9, (d = 0 ∨ d = 3 ∨ d = 6) ∨
      ∃ c : Column, d = res (2^c.val) ∨ d = -res (2^c.val) := by decide +kernel
  exact this d

end Nine
