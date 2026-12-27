import LocalXII.BoxScale

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Full
open SignReserve Schedule Compression Cost
open scoped Classical
variable {n d D k i a b u v j r : ℕ} {m : ℕ → ℕ} {P G T L : ℤ[X]} {H : ℕ → ℤ}
  {W : ℕ → ℝ} {mode : Option ℤ} {δ : ℝ} {x : Fin n → ℝ} {σ : ℤ}

def lpBits (D n u : ℕ) := 2*u + mapBits D n + 2

def vectorBits (D n u : ℕ) := pointBits n (D+n) (lpBits D n u) + u

def get (Q : Query) (F : DetZ) (P T : ℤ[X]) (mode : Option ℤ) (n a b : ℕ)
    (i : Fin n) : ℝ :=
  solve Q F univ (matrix P mode a) (rhs n P T b) (List.finRange n) i

def fill (Q : Query) (F : DetZ) (P T : ℤ[X]) (mode : Option ℤ) (n a b : ℕ) :=
  expandPoint a b (get Q F P T mode n a b)

structure Form (a b u : ℕ) (δ : ℝ) : Prop where
  pos : 0 < b
  num : a ≤ 2^u
  den : b ≤ 2^u
  frac : (a:ℝ)/b = 1-δ

theorem col_bits (c : Circle D P) (h : i ≤ n) (j : Fin P.natDegree) :
    |column P i j| ≤ (2:ℤ)^mapBits D n := by
  have b := c.column h j.val
  rw [coeff_map] at b
  have p := b.trans (cheaper (Nat.mul_le_mul_right (Spec.digits n) (Nat.le_succ D)))
  change |((column P i j:ℤ):ℝ)| ≤ _ at p
  exact_mod_cast p

theorem matrix_bits (c : Circle D P) (f : Form a b u δ) (sg : Input.Valid n mode)
    (i : Fin n) (j) : |matrix P mode a i j| ≤ (2:ℤ)^lpBits D n u := by
  cases j with
  | inl j =>
    rw [matrix,abs_mul,Int.abs_natCast]
    have up : (a:ℤ) ≤ 2^u := by exact_mod_cast f.num
    apply (mul_le_mul up (col_bits c i.isLt.le j) (abs_nonneg _) (by positivity)).trans
    rw [← pow_add]
    exact pow_le_pow_right₀ (by decide) (by unfold lpBits; omega)
  | inr j =>
    rw [matrix,wall.eq_def]
    cases mode with
    | none => rw [abs_zero]; positivity
    | some σ =>
      apply le_trans (b:=2)
      · have := (sg _ rfl).1
        unfold Bit at this
        dsimp only
        rw [abs_le]
        split_ifs <;> omega
      · simpa only [pow_one] using (pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2)
          (by unfold lpBits; omega : 1 ≤ lpBits D n u))

theorem rhs_bits (f : Form a b u δ) (h : Bits u T)
    (n D P j) : |rhs n P T b j| ≤ (2:ℤ)^lpBits D n u := by
  cases j with
  | inl j =>
    rw [rhs,abs_mul,Int.abs_natCast]
    have up : (b:ℤ) ≤ 2^u := by exact_mod_cast f.den
    apply (mul_le_mul up ((bits_iff.mp h) j) (abs_nonneg _) (by positivity)).trans
    rw [← pow_add]
    exact pow_le_pow_right₀ (by decide) (by unfold lpBits; omega)
  | inr j => rw [rhs,abs_zero]; positivity

theorem box_budget (c : Circle D P) (f : Form a b u δ) (sg : Input.Valid n mode)
    (h : Bits u T) (Q : Query) :
    Budget Q univ (matrix P mode a) (rhs n P T b) (List.finRange n)
       n (D+n) (lpBits D n u) := by
  apply ask_budget Q _ _ _ _ _ (matrix_bits c f sg) (rhs_bits f h n D P)
  · simp
  · simpa using c.size
  · simp

end Full

end
end LocalXII
