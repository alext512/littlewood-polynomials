import XII.Finite

/-! The actual independent sites, signed folded columns and odd centers of A §5. -/
namespace XII
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

variable {n k i : ℕ} {r : Bool} {V H : ℤ[X]}

def independent (n : ℕ) (r : Bool) := if r then n/2 else n

def fold (n k : ℕ) (r : Bool) (V : ℤ[X]) :=
  if r then V + turn k (n-1) V else V

def center (n k : ℕ) (r : Bool) := fold n k r (ones ℤ (independent n r))

def shift (n k : ℕ) (r : Bool) (V : ℤ[X]) :=
  center n k r + 2*fold n k r V

structure OddWord (n k : ℕ) (r : Bool) (H : ℤ[X]) : Prop where
  grade : H.natDegree < n
  odd : ∀ i < n, Odd (H.coeff i)
  mirror : Meets r n k H.coeff

theorem independent_le (n : ℕ) (r : Bool) : independent n r ≤ n := by
  unfold independent
  split <;> omega

theorem Guards.independent_ge (h : Guards n k) (r : Bool) :
    (modulus n k).natDegree ≤ independent n r := by
  have := h.mod_room
  unfold independent
  split <;> omega

theorem Guards.independent_pos (h : Guards n k) (r : Bool) : 0 < independent n r := by
  have := h.order
  have := h.pos
  unfold independent
  split <;> omega

theorem fold_add (n k : ℕ) (r : Bool) (V U : ℤ[X]) :
    fold n k r (V+U) = fold n k r V + fold n k r U := by
  unfold fold
  split
  · rw [turn_add]; ring
  rfl

theorem fold_sub (n k : ℕ) (r : Bool) (V U : ℤ[X]) :
    fold n k r (V-U) = fold n k r V - fold n k r U := by
  unfold fold
  split
  · rw [turn_sub]; ring
  rfl

theorem fold_two (n k : ℕ) (r : Bool) (V : ℤ[X]) :
    fold n k r (2*V) = 2*fold n k r V := by rw [two_mul,fold_add,two_mul]

theorem shift_eq (n k : ℕ) (r : Bool) (V : ℤ[X]) :
    shift n k r V = fold n k r (ones ℤ (independent n r) + 2*V) := by
  rw [shift,center,fold_add,fold_two]

theorem fold_degree (h : V.natDegree < n) (k : ℕ) (r : Bool) :
    (fold n k r V).natDegree < n := by
  unfold fold
  split
  · have := turn_le k (show V.natDegree ≤ n-1 by omega)
    exact (natDegree_add_le _ _).trans_lt (max_lt h (by omega))
  exact h

theorem fold_mirror (h : V.natDegree < n) (k : ℕ) (r : Bool) : Meets r n k (fold n k r V).coeff := by
  intro hr
  subst r
  have he := fold_degree h k true
  apply (turn_fixed_iff (by omega : 0 < n) (by omega : (fold n k true V).natDegree ≤ n-1)).mp
  simp only [fold,if_true,turn_add,turn_turn,add_comm]

theorem fold_first (h : V.natDegree < independent n r) (hi : i < independent n r) (k : ℕ) :
    (fold n k r V).coeff i = V.coeff i := by
  cases r
  · rfl
  simp only [independent,if_true] at h hi
  rw [fold,if_pos rfl,coeff_add,turn_coeff,revAt_le (by omega),
    coeff_eq_zero_of_natDegree_lt (by omega : V.natDegree < n-1-i),mul_zero,add_zero]

theorem shift_degree (h : V.natDegree < independent n r) (k : ℕ) :
    (shift n k r V).natDegree < n := by
  rw [shift_eq]
  apply fold_degree
  apply lt_of_lt_of_le _ (independent_le n r)
  apply (natDegree_add_le _ _).trans_lt
  rw [← word_const]
  exact max_lt ((word_degree _ _).trans_lt (by omega))
    (natDegree_mul_le.trans_lt (by rw [natDegree_ofNat,zero_add]; exact h))

theorem shift_mirror (h : V.natDegree < independent n r) (k : ℕ) :
    Meets r n k (shift n k r V).coeff := by
  rw [shift_eq]
  apply fold_mirror
  apply lt_of_lt_of_le _ (independent_le n r)
  apply (natDegree_add_le _ _).trans_lt
  rw [← word_const]
  exact max_lt ((word_degree _ _).trans_lt (by omega))
    (natDegree_mul_le.trans_lt (by rw [natDegree_ofNat,zero_add]; exact h))

theorem shift_first (h : V.natDegree < independent n r) (hi : i < independent n r) (k : ℕ) :
    (shift n k r V).coeff i = 1 + 2*V.coeff i := by
  have hu : (ones ℤ (independent n r)).natDegree < independent n r := by
    rw [← word_const]
    exact (word_degree _ _).trans_lt (by omega)
  rw [shift,center,coeff_add,coeff_ofNat_mul,fold_first hu hi,fold_first h hi,
    ← word_const,word_coeff _ hi]

theorem shift_odd (h : V.natDegree < independent n r) (he : Even n) (k : ℕ) :
    OddWord n k r (shift n k r V) := by
  have hm := shift_mirror h k
  refine ⟨shift_degree h _,?_,hm⟩
  have hh (i : ℕ) (hi : i < independent n r) : Odd ((shift n k r V).coeff i) := by
    rw [shift_first h hi]
    exact odd_one.add_even (even_two.mul_right _)
  intro i hi
  by_cases hu : i < independent n r
  · exact hh _ hu
  have hr : r = true := by cases r <;> simp_all [independent]
  have hx : n-1-i < independent n r := by
    rw [independent,if_pos hr] at hu ⊢
    rw [Nat.even_iff] at he
    omega
  have hv := hm hr _ (by omega : n-1-i < n)
  rw [show n-1-(n-1-i) = i by omega] at hv
  rw [hv]
  exact (show Odd ((-1:ℤ)^k) from odd_one.neg.pow).mul (hh _ hx)

end
end XII
