import LocalXII.RequestBound
import LocalXII.ImageTicket
import LocalXII.ReadAccount

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Requests
open SignReserve Schedule Cost Resources
open scoped Matrix
variable {n d s q w b a i D k u v : ℕ} {e : Entry} {l : Book} {F : DetZ}
  {τ : ℕ → ℕ} {mode : Option ℤ} {L G : ℤ[X]} {x : Data}

/-- Also cover a list satisfying just Small, with no division assumptions on its layers. -/
def wide (D : ℕ) := D*D+D

theorem size_before (h : Small D e) :
    ∑ t ∈ Icc 1 D, before e.g e.s t ≤ D :=
  (sum_le_sum (fun t _ => before_le e.g e.s t)).trans h.mass

theorem loose_size (h : Small D e) :
    Circle (wide D) (layers D (before e.g e.s)) := by
  refine ⟨layers_monic _ _,?_,?_⟩
  · rw [layers,Polynomial.map_prod]
    exact UnitRoots.prod _ _ fun t ht => by
      rw [Polynomial.map_pow,map_cyclotomic]
      exact (unit_cyclo (mem_Icc.mp ht).1).pow _
  · rw [layer_size]
    calc
      _ ≤ ∑ t ∈ Icc 1 D, before e.g e.s t * D := sum_le_sum fun t ht =>
        Nat.mul_le_mul_left _ ((Nat.totient_le t).trans (mem_Icc.mp ht).2)
      _ ≤ D*D := by rw [← sum_mul]; exact Nat.mul_le_mul_right _ (size_before h)
      _ ≤ wide D := Nat.le_add_right _ _

theorem wide_degree (h : Small D e) :
    Circle (wide D) (cyclotomic e.s ℤ) := by
  have p := cycle h.mem
  exact ⟨p.monic,p.unit,p.size.trans (Nat.le_add_left _ _)⟩

theorem design_size (h : Small D e) :
    ∀ i j, |mult (cyclotomic e.s ℤ) (generator (before e.g e.s) D e.s) i j|
      ≤ 2^matrixBits (wide D) := by
  intro i j
  have sm : j.val ≤ wide D := j.isLt.le.trans (wide_degree h).size
  have fit := (loose_size h).size
  have b : (layers D (before e.g e.s) * X^j.val).natDegree ≤ wide D + wide D :=
    natDegree_mul_le.trans (Nat.add_le_add fit (by rwa [natDegree_X_pow]))
  have z := ((loose_size h).bits.mul (bit_monomial j.val) fit).hasse b (before e.g e.s e.s)
  have short := (natDegree_hasseDeriv_le _ (before e.g e.s e.s)).trans ((Nat.sub_le _ _).trans b)
  rw [Cost.mult,Matrix.of_apply,generator_row h.mem]
  apply (bits_iff.mp ((z.rem (wide_degree h) short).mono (le_max_right _ _)))

theorem rhs_size (h : Small D e) : ∀ i,
    |Cost.vec (cyclotomic e.s ℤ) (fee (before e.g e.s) D e.s) i|
      ≤ 2^matrixBits (wide D) := by
  have di : D ≤ wide D := Nat.le_add_left _ _
  have cap := (fee_count h.mem (size_before h)).trans
    (Nat.pow_le_pow_right (by decide : 0 < 2)
      ((Nat.mul_le_mul di (Nat.add_le_add di di)).trans (le_max_left _ _ :
        _ ≤ matrixBits (wide D))))
  intro i
  rw [Cost.vec,show ((fee (before e.g e.s) D e.s:ℕ):ℤ[X]) =
    C (fee (before e.g e.s) D e.s:ℤ) by rw [map_natCast],coeff_C]
  split
  · rw [abs_of_nonneg (by positivity : 0 ≤ (fee (before e.g e.s) D e.s:ℤ))]
    exact_mod_cast cap
  · rw [abs_zero]; positivity

end Requests

end
end LocalXII
