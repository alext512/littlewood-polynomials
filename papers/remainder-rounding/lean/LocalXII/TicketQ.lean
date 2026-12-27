import LocalXII.CramerQ
import LocalXII.FeeQ

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Cost
open SignReserve Schedule Compression
open scoped Classical
variable {n d s j D u v q b : ℕ} {m g : ℕ → ℕ} {mode : Option ℤ}
  {L P G T : ℤ[X]} {A B W : ℝ[X]} {x y : ℝ}
open scoped Matrix
open Input
variable {U V J : ℤ[X]} {a : ℕ}
theorem generator_row (hs : s ∈ Icc 1 D) (g : ℕ → ℕ) (j : ℕ) :
    (X^j * generator g D s)%ₘ cyclotomic s ℤ =
      hasseDeriv (g s) (layers D g * X^j)%ₘ cyclotomic s ℤ := by
  obtain ⟨z,hz⟩ := primitive (mem_Icc.mp hs).1
  apply modByMonic_eq_of_dvd_sub (cyclotomic.monic s ℤ)
  apply (cyclo_dvd_iff (mem_Icc.mp hs).1 hz _).mpr
  rw [map_sub,sub_eq_zero]
  have v := layer_jet hs hz g (X^j)
  rw [jet,hasse_map,eval_map,eval_map,eval_map] at v
  rw [map_mul,mul_comm]
  exact v.symm

def matrixBits (D : ℕ) :=
  max (D*(D+D)) ((D+D)+(D+0+Spec.digits D)+mapBits D (D+D))

def ticketBits (D : ℕ) := minorBits D (matrixBits D)

theorem generator_size (hs : s ∈ Icc 1 D) (fit : (layers D g).natDegree ≤ D) :
    ∀ i j, |mult (cyclotomic s ℤ) (generator g D s) i j| ≤ 2^matrixBits D := by
  intro i j
  have sm : j.val ≤ D := j.isLt.le.trans (cycle hs).size
  have b : (layers D g * X^j.val).natDegree ≤ D+D :=
    natDegree_mul_le.trans (Nat.add_le_add fit (by rwa [natDegree_X_pow]))
  have h := ((products g fit).bits.mul (bit_monomial j.val) fit).hasse b (g s)
  have short := (natDegree_hasseDeriv_le _ (g s)).trans ((Nat.sub_le _ _).trans b)
  rw [mult,Matrix.of_apply,generator_row hs]
  apply (bits_iff.mp ((h.rem (cycle hs) short).mono (le_max_right _ _)))

theorem ticket_bound (hs : s ∈ Icc 1 D) (fit : (layers D g).natDegree ≤ D)
    (h : ticket s D g V) : Bits (ticketBits D) V := by
  have p := mem_Icc.mp hs
  have count := (layer_count D g).trans fit
  have bound : fee g D s ≤ 2^matrixBits D :=
    (fee_count hs count).trans (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
  have small : V.natDegree < (cyclotomic s ℤ).natDegree := by rw [natDegree_cyclotomic]; exact h.1
  have z := solved_size (cyclotomic.monic _ _) small h.2 (fee_pos p.1 _ _) bound
    (generator_size hs fit)
  have le := (cycle hs).size
  exact z.mono (Nat.mul_le_mul (Nat.add_le_add_right le _) le)

end Cost

end
end LocalXII
