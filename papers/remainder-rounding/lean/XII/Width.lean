import XII.Lattice

/-! Integer heights for all three tests, including any running subtotal. -/
namespace XII
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

variable {n k i d j : ℕ} {R : ℤ[X]} {c : ℝ} {r : Bool}

theorem Range.two_digit (h : Range n k) : 2^rank n k ≤ digitBound n k := by
  have hn := h.npos
  refine le_trans ?_ (Nat.le_mul_of_pos_left (capCol n k) hn)
  exact (Nat.pow_le_pow_left (by omega : 2 ≤ 1+2*n) _).trans (F167.cap_dominates h.rank_pos _)

theorem Range.digit_pos (h : Range n k) : 0 < digitBound n k := h.npos.trans_le h.digit_ge

theorem Range.choose_size (h : Range n k) (hj : j ≤ rank n k) (i : ℕ) :
    j.choose i ≤ digitBound n k := by
  by_cases hp : j = 0
  · subst j
    cases i <;> simp
    exact h.digit_pos
  exact ((Nat.choose_le_two_pow j i (Nat.pos_of_ne_zero hp)).le.trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) hj)).trans h.two_digit

theorem Guards.linear_width (h : Guards n k) (A B : ℕ → ℤ)
    (ha : ∀ j < (modulus n k).natDegree, |A j| ≤ (digitBound n k:ℤ))
    (hb : ∀ j < (modulus n k).natDegree, |B j| ≤ 2*(digitBound n k:ℤ))
    (S : Finset ℕ) (hs : S ⊆ range (modulus n k).natDegree) :
    |∑ j ∈ S, A j * B j| ≤ ((2 * digitBound n k ^ 3:ℕ):ℤ) := by
  rw [show 2 * digitBound n k ^ 3 = digitBound n k * (digitBound n k * (2 * digitBound n k))
    by ring]
  apply sum_width
  · have hh := card_le_card hs
    rw [card_range] at hh
    exact hh.trans (h.mod_short.le.trans h.digit_ge)
  intro j hj
  have he := mem_range.mp (hs hj)
  rw [abs_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
  exact mul_le_mul (ha _ he) (hb _ he) (abs_nonneg _) (by positivity)

theorem Guards.arithmetic_width (h : Guards n k) (hr : Size (digitBound n k) R)
    (u : Fin (modulus n k).natDegree → Bool) (i : ℕ) (r : Bool)
    (S : Finset ℕ) (hs : S ⊆ range (modulus n k).natDegree) :
    let M : ℤ := (2 * digitBound n k ^ 3:ℕ)
    |∑ j ∈ S, R.coeff j*(j.choose i:ℤ)| ≤ M ∧
    |∑ j ∈ S, R.coeff j*((-1:ℤ)^k * coord (modulus n k) (n-1-j) i)| ≤ M ∧
    |∑ j ∈ S, (bitPoly u).coeff j * column n k r j i| ≤ M := by
  have hz : (0:ℤ) < digitBound n k := by exact_mod_cast h.digit_pos
  refine ⟨h.linear_width R.coeff (fun j => (j.choose i:ℤ)) (fun j _ => hr j) ?_ S hs,
    h.linear_width R.coeff (fun j => (-1:ℤ)^k * coord (modulus n k) (n-1-j) i)
      (fun j _ => hr j) ?_ S hs,
    h.linear_width (bitPoly u).coeff (fun j => column n k r j i) ?_ ?_ S hs⟩
  · intro j hj
    dsimp only
    rw [abs_of_nonneg (by positivity)]
    exact le_trans (by exact_mod_cast h.choose_size (hj.le.trans h.ranks) i)
      (by omega : (digitBound n k:ℤ) ≤ 2*(digitBound n k:ℤ))
  · intro j _
    rw [abs_mul,abs_neg_one_pow,one_mul]
    exact (h.coord_digit (by omega) i).trans (by omega)
  · intro j _
    rcases bit_values u j with hj | hj <;> rw [hj] <;> norm_num
    omega
  intro j hj
  exact (h.col_size (hj.le.trans h.mod_short.le) r i).trans (by
    gcongr; exact_mod_cast Nat.le_mul_of_pos_left (capCol n k) h.npos)

end
end XII
