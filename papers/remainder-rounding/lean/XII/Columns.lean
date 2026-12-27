import XII.BinaryCoset

/-! Monic recurrence and the exact folded columns for the binary elimination. -/
namespace XII
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

variable {n k d j : ℕ} {r : Bool} {V : ℤ[X]}

def column (n k : ℕ) (r : Bool) (j i : ℕ) :=
  coord (modulus n k) j i + if r then (-1:ℤ)^k * coord (modulus n k) (n-1-j) i else 0

theorem Range.column_recurs (h : Range n k) (i : ℕ) (r : Bool) :
    Recurs n (modulus n k) (fun j => column n k r j i) := by
  have hc := coord_recurs h.monic n i
  cases r
  · simpa only [column,Bool.false_eq_true,if_false,add_zero] using hc
  exact hc.add (hc.reflect h.reciprocal)

theorem turn_sum (hv : V.natDegree < n) (k : ℕ) (P : ℤ[X]) (i : ℕ) :
    ((turn k (n-1) V) %ₘ P).coeff i =
    ∑ j ∈ range n, V.coeff j * ((-1:ℤ)^k * coord P (n-1-j) i) := by
  have ht := turn_le k (show V.natDegree ≤ n-1 by omega)
  rw [coeff_mod P (by omega : (turn k (n-1) V).natDegree < n),
    ← sum_range_reflect _ n]
  refine sum_congr rfl fun j hj => ?_
  have := mem_range.mp hj
  rw [turn_coeff,revAt_le (by omega),show n-1-(n-1-j)=j by omega]
  ring

theorem folded_columns (hv : V.natDegree < d) (hd : d ≤ n) (k : ℕ) (r : Bool) (i : ℕ) :
    (fold n k r V %ₘ modulus n k).coeff i =
    ∑ j ∈ range d, V.coeff j * column n k r j i := by
  have hh := hv.trans_le hd
  refine Eq.trans ?_ (sum_subset (range_mono hd) (f:=fun j => V.coeff j * column n k r j i)
    (fun j _ hj => by
      dsimp only
      rw [coeff_eq_zero_of_natDegree_lt (hv.trans_le (le_of_not_gt (mt mem_range.mpr hj))),
        zero_mul])).symm
  cases r
  · simp only [fold,column,Bool.false_eq_true,if_false,add_zero,coeff_mod _ hh]
  rw [fold,if_pos rfl,add_modByMonic,coeff_add,turn_sum hh,coeff_mod _ hh]
  simp only [column,if_true,mul_add,sum_add_distrib]

theorem shift_columns (hv : V.natDegree < d) (hd : d ≤ n) (k : ℕ) (r : Bool) (i : ℕ) :
    (shift n k r V %ₘ modulus n k).coeff i =
    (center n k r %ₘ modulus n k).coeff i +
      2 * ∑ j ∈ range d, V.coeff j * column n k r j i := by
  rw [shift,add_modByMonic,coeff_add,← _root_.map_ofNat C 2,C_mul',smul_modByMonic,
    smul_eq_C_mul,coeff_C_mul,folded_columns hv hd]

theorem center_columns (h : Guards n k) (r : Bool) (i : ℕ) :
    (center n k r %ₘ modulus n k).coeff i =
    ∑ j ∈ range (independent n r), column n k r j i := by
  rw [center,← word_const]
  have hi := h.independent_pos r
  rw [folded_columns ((word_degree _ _).trans_lt (by omega : independent n r - 1 < independent n r))
    (independent_le _ _)]
  exact sum_congr rfl fun j hj => by rw [word_coeff _ (mem_range.mp hj),one_mul]

theorem bit_values {d : ℕ} (u : Fin d → Bool) (i : ℕ) :
    (bitPoly u).coeff i = 0 ∨ (bitPoly u).coeff i = 1 := by
  by_cases hi : i < d
  · rw [bitPoly,word_coeff _ hi,dif_pos hi]
    split <;> simp
  by_cases hd : d = 0
  · simp [hd,bitPoly,wordPoly]
  exact Or.inl (coeff_eq_zero_of_natDegree_lt
    ((bit_degree (Nat.pos_of_ne_zero hd) u).trans_le (le_of_not_gt hi)))

end
end XII
