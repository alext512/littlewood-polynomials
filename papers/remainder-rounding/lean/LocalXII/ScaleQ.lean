import LocalXII.WholeQ

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Cost
open SignReserve Schedule Compression
open scoped Classical
variable {n d s j D u v q b : ℕ} {m g : ℕ → ℕ} {mode : Option ℤ}
  {L P G T : ℤ[X]} {A B W : ℝ[X]} {x y : ℝ}

theorem mapped (q : ℕ) (Z : ℤ[X]) : Scales q (Z.map toReal) := by
  intro i
  rw [coeff_map]
  exact integer q _

theorem Scales.add (a : Scales q A) (b : Scales q B) : Scales q (A+B) :=
  fun i => by rw [coeff_add]; exact (a i).add (b i)

theorem Scales.sub (a : Scales q A) (b : Scales q B) : Scales q (A-B) :=
  fun i => by rw [coeff_sub]; exact (a i).sub (b i)

theorem Scales.mul (a : Scales u A) (b : Scales v B) : Scales (u*v) (A*B) :=
  fun i => by
    rw [coeff_mul]
    exact whole_sum _ _ (fun t _ => (a t.1).mul (b t.2))

theorem Scales.offset (a : Scales u A) (v : ℕ) : Scales (u*v) A :=
  fun i => (a i).offset v

theorem Scales.lin (a : Scales u A) (c : Whole v x) : Scales (v*u) (C x * A) :=
  fun i => by rw [coeff_C_mul]; exact c.mul (a i)

theorem Scales.pow (a : Scales q A) (j : ℕ) : Scales (q^j) (A^j) := by
  induction j with
  | zero => simp only [pow_zero]; simpa using mapped 1 1
  | succ j ih => rw [pow_succ,pow_succ]; exact ih.mul a

theorem scales_prod (S : Finset ℕ) (q : ℕ → ℕ) (f : ℕ → ℝ[X])
    (h : ∀ i ∈ S, Scales (q i) (f i)) : Scales (∏ i ∈ S, q i) (∏ i ∈ S, f i) := by
  induction S using Finset.induction_on with
  | empty => simp only [prod_empty]; simpa using mapped 1 1
  | @insert i S hi ih =>
    rw [prod_insert hi,prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih fun a ha => h _ (mem_insert_of_mem ha))

theorem Scales.mix (a : Scales q A) (n : ℕ) (mode : Option ℤ) :
    Scales q (LocalXII.mix n A mode) := by
  cases mode with
  | none => exact a
  | some σ =>
    refine a.add ?_
    intro i
    rw [coeff_C_mul,coeff_reflect]
    simpa using (integer 1 σ).mul (a (revAt (n-1) i))

end Cost

end
end LocalXII
