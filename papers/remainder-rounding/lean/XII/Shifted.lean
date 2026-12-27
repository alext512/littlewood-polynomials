import XII.Activity

/-! Only the equal frequency can have a nontrivial masked mean at an equal active degree. -/
namespace XII.Frame
open Finset Filter Polynomial Arithmetic
open Arithmetic.Legendre
open scoped Classical Topology ComplexConjugate
noncomputable section

variable {P Q n k l r d t e Z D i j : ℕ} {m : ℕ → ℕ} {H G : ℤ[X]} {z w : ℂ} {τ ε : ℝ}

theorem coprime_product (hz : IsPrimitiveRoot z d) (hw : IsPrimitiveRoot w e)
    (hc : d.Coprime e) : IsPrimitiveRoot (z*w) (d*e) := by
  apply (IsPrimitiveRoot.iff_def _ _).mpr
  constructor
  · rw [mul_pow,pow_mul,hz.pow_eq_one,one_pow,mul_comm d e,pow_mul,hw.pow_eq_one,
      one_pow,one_mul]
  intro a ha
  have he := phase_period ha e
  have hd := phase_period ha d
  rw [mul_pow,hw.pow_eq_one,mul_one] at he
  rw [mul_pow,hz.pow_eq_one,one_mul] at hd
  exact hc.mul_dvd_of_dvd_of_dvd ((hz.pow_of_coprime e hc.symm).dvd_of_pow_eq_one _ he)
    ((hw.pow_of_coprime d hc).dvd_of_pow_eq_one _ hd)

theorem shifted_order (hp : Pair P e) (hz : IsPrimitiveRoot z d) (hw : IsPrimitiveRoot w e)
    (hs : (z * conj w)^P = 1) (hne : z ≠ w) :
    ∃ a : ℕ, Pair a e ∧ d = a*e := by
  let y := z * conj w
  have hy : orderOf y ∣ P := orderOf_dvd_iff_pow_eq_one.mpr hs
  have hu := primitive_norm hp.right.pos hw
  have hn : orderOf y ≠ 1 := by
    intro he
    have hh := (IsPrimitiveRoot.orderOf y).pow_eq_one
    rw [he,pow_one] at hh
    exact hne ((phase_one hu).mp hh)
  have hc : Pair (orderOf y) e := hp.divisors hy dvd_rfl hn hp.right.ne_one
  have hf := coprime_product (IsPrimitiveRoot.orderOf y) hw hc.coprime
  have he : y*w = z := by
    dsimp only [y]
    rw [mul_assoc,mul_comm (conj w), (phase_one hu).mpr rfl,mul_one]
  rw [he] at hf
  exact ⟨orderOf y,hc,hz.unique hf⟩

theorem Active.source (ha : Active P Q r l e j) (h : Balanced P Q r n k l) :
    Pair P e := by
  rcases ha with ⟨rfl,_⟩|⟨he,_,hh,_⟩
  · exact h.toPair
  exact ⟨h.left,he,hh.symm⟩

theorem Active.avoids (ha : Active P Q r l e j) (h : Balanced P Q r n k l)
    (hz : IsPrimitiveRoot z d) (hw : IsPrimitiveRoot w e)
    (hi : j < copies n k d) (hne : z ≠ w) : (z*conj w)^P ≠ 1 := by
  intro hs
  obtain ⟨a,hp,rfl⟩ := shifted_order (ha.source h) hz hw hs hne
  have hc := hi
  rw [hp.copies_eq] at hc
  split_ifs at hc with hh
  · rcases ha with ⟨_,hr,_⟩|⟨_,he,_⟩
    · have := h.grid.parameter
      omega
    have hm := h.mixed _ (hp.mixed_iff.mpr hh)
    exact (not_lt_of_ge ((Nat.le_mul_of_pos_left e hp.left.pos).trans hm.le)) he
  omega

end
end XII.Frame
