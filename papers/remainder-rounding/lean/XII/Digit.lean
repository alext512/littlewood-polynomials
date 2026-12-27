import XII.Spectrum
import XII.PeriodChoice

/-! The selected digit, its exact density, and uniqueness on every parent residue. -/
namespace XII
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

variable {P Q n i j d : ℕ}

def radix (P : ℕ) := if P.minFac = 2 then P else P.minFac

def child (P : ℕ) := P/radix P

def selected (P i : ℕ) : Prop := i%P < child P

def digit (P i : ℕ) : ℕ := i / child P % radix P

def parent (P Q : ℕ) := child P * Q

theorem radix_pos (hp : IsPrimePow P) : 0 < radix P := by
  unfold radix
  split
  · exact hp.pos
  exact Nat.minFac_pos _

theorem radix_dvd (P : ℕ) : radix P ∣ P := by
  unfold radix
  split
  · exact dvd_rfl
  exact Nat.minFac_dvd _

theorem radix_le (hp : IsPrimePow P) : radix P ≤ P := Nat.le_of_dvd hp.pos (radix_dvd _)

theorem split_digit (P : ℕ) : radix P * child P = P := Nat.mul_div_cancel' (radix_dvd P)

theorem child_dvd (P : ℕ) : child P ∣ P := Nat.div_dvd_of_dvd (radix_dvd P)

theorem child_pos (hp : IsPrimePow P) : 0 < child P := Nat.div_pos (radix_le hp) (radix_pos hp)

theorem child_le (P : ℕ) : child P ≤ P := Nat.div_le_self _ _

theorem child_binary (hp : IsPrimePow P) (he : P.minFac = 2) : child P = 1 := by
  rw [child,radix,if_pos he,Nat.div_self hp.pos]

theorem selected_iff (hp : IsPrimePow P) (i : ℕ) : selected P i ↔ digit P i = 0 := by
  rw [selected,digit,← Nat.mod_mul_left_div_self,split_digit,Nat.div_eq_zero_iff,
    or_iff_right (child_pos hp).ne']

theorem selected_two (hp : IsPrimePow P) (he : P.minFac = 2) (i : ℕ) :
    selected P i ↔ P ∣ i := by
  rw [selected,child_binary hp he,Nat.lt_one_iff,Nat.dvd_iff_mod_eq_zero]

theorem selected_odd (hp : IsPrimePow P) (he : P.minFac ≠ 2) (i : ℕ) :
    selected P i ↔ i / (P/P.minFac) % P.minFac = 0 := by
  rw [selected_iff hp,digit,child,radix,if_neg he]

theorem parent_formula (hp : IsPrimePow P) (Q : ℕ) : parent P Q = P*Q/radix P := by
  rw [parent,← Nat.mul_div_cancel_left (child P * Q) (radix_pos hp),← mul_assoc,split_digit]

theorem parent_pos (h : Pair P Q) : 0 < parent P Q :=
  Nat.mul_pos (child_pos h.left) h.right.pos

theorem parent_dvd (P Q : ℕ) : parent P Q ∣ P*Q := mul_dvd_mul_right (child_dvd P) Q

theorem selected_unique (h : Pair P Q) (hi : selected P i) (hj : selected P j)
    (he : i ≡ j [MOD parent P Q]) : i ≡ j [MOD P*Q] := by
  apply (Nat.modEq_and_modEq_iff_modEq_mul h.coprime).mp
  refine ⟨?_,he.of_dvd (dvd_mul_left _ _)⟩
  have hh := he.of_dvd (dvd_mul_right (child P) Q)
  change i % P = j % P
  rw [← Nat.mod_eq_of_lt hi,← Nat.mod_eq_of_lt hj,Nat.mod_mod_of_dvd i (child_dvd P),
    Nat.mod_mod_of_dvd j (child_dvd P)]
  exact hh

def weightJ (P i : ℕ) : ℂ := if selected P i then radix P else 0

def blank (P i : ℕ) : ℝ := if selected P i then 1 else 0

theorem weight_period (P : ℕ) : Function.Periodic (weightJ P) P := by
  intro i
  unfold weightJ selected
  rw [Nat.add_mod_right]

theorem blank_period (P : ℕ) : Function.Periodic (blank P) P := by
  intro i
  unfold blank selected
  rw [Nat.add_mod_right]

theorem blank_one (P : ℕ) : ∑ i ∈ range P, blank P i = child P := by
  have he : (range P).filter (selected P) = range (child P) := by
    ext i
    rw [mem_filter,mem_range,mem_range]
    exact ⟨fun ⟨hi,h⟩ => by simpa only [selected,Nat.mod_eq_of_lt hi] using h,
      fun h => ⟨h.trans_le (child_le P),by rwa [selected,Nat.mod_eq_of_lt (h.trans_le (child_le P))]⟩⟩
  simp only [blank,sum_boole,he,card_range]

theorem weight_mean (hp : IsPrimePow P) (hd : P ∣ n) :
    ∑ i ∈ range n, weightJ P i = (n:ℂ) := by
  have he : ∑ i ∈ range P, weightJ P i = (P:ℂ) := by
    have hh (i : ℕ) : weightJ P i = (radix P:ℂ)*(blank P i:ℂ) := by
      unfold weightJ blank
      split <;> simp
    simp only [hh,← mul_sum,← Complex.ofReal_sum,blank_one,Complex.ofReal_natCast,
      ← Nat.cast_mul,split_digit]
  rw [cycle_full (weight_period P) hp.pos hd,he,← Nat.cast_mul,Nat.div_mul_cancel hd]

theorem density (hp : IsPrimePow P) (hd : P ∣ n) :
    ∑ i ∈ range n, blank P i = (n:ℝ) / radix P := by
  rw [cycle_full (blank_period P) hp.pos hd,blank_one,eq_div_iff (by exact_mod_cast
    (radix_pos hp).ne'),mul_assoc,mul_comm (child P:ℝ),← Nat.cast_mul,split_digit,
    ← Nat.cast_mul,Nat.div_mul_cancel hd]

end
end XII
