import LocalXII.ProjectionQ

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Cost
open SignReserve Schedule Compression
open scoped Classical
variable {n d s j D u v q b : ℕ} {m g : ℕ → ℕ} {mode : Option ℤ}
  {L P G T : ℤ[X]} {A B W : ℝ[X]} {x y : ℝ}

theorem Height.mul (a : Height u A) (c : Height v B) (lo : A.natDegree ≤ D) :
    Height (u+v+Spec.digits D) (A*B) := by
  intro i
  rw [← pack_back (P:=A) (Nat.lt_succ_of_le lo),pack,sum_mul,finset_sum_coeff]
  refine sum_cost _ (fun j _ => ?_)
  rw [mul_assoc,coeff_C_mul,mul_comm (X^j),coeff_mul_X_pow',abs_mul,pow_add]
  refine mul_le_mul (a j) ?_ (abs_nonneg _) (by positivity)
  split
  · exact c _
  · rw [abs_zero]; positivity

theorem Bits.add (a : Bits b P) (c : Bits b G) : Bits (b+1) (P+G) := by
  rw [Bits,Polynomial.map_add]
  exact Height.add a c

theorem Bits.sub (a : Bits b P) (c : Bits b G) : Bits (b+1) (P-G) := by
  rw [Bits,Polynomial.map_sub]
  exact Height.sub a c

theorem Bits.mul (a : Bits u P) (c : Bits v G) (lo : P.natDegree ≤ D) :
    Bits (u+v+Spec.digits D) (P*G) := by
  rw [Bits,Polynomial.map_mul]
  exact Height.mul a c (natDegree_map_le.trans lo)

theorem Bits.hasse (a : Bits b P) (d : P.natDegree ≤ D) (j : ℕ) :
    Bits (D+b) (hasseDeriv j P) := by
  rw [Bits,← hasse_map]
  exact Height.hasse a (natDegree_map_le.trans d) _

theorem Bits.rem (a : Bits b P) (c : Circle D G) (low : P.natDegree ≤ n) :
    Bits (b+mapBits D n) (P %ₘ G) := by
  rw [Bits,Polynomial.map_modByMonic toReal c.monic]
  exact Height.rem a c (natDegree_map_le.trans low)

theorem Bits.mix (a : Bits b P) (n : ℕ) (val : ∀ σ, mode = some σ → Bit σ) :
    Bits (b+1) (LocalXII.mix n P mode) := by
  rw [Bits,mix_map]
  exact Height.mix a _ val

theorem Bits.twice (a : Bits b P) : Bits (b+1) (2*P) := by
  rw [two_mul]; exact a.add a

theorem bit_monomial (j : ℕ) : Bits 0 (X^j) := by
  rw [bits_iff]
  intro i
  rw [coeff_X_pow]
  split <;> norm_num

end Cost

end
end LocalXII
