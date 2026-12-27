import LocalXII.ModBasis

namespace LocalXII
open Polynomial Finset SignReserve
noncomputable section

namespace Demo
open scoped Classical

namespace Modular
variable {b j i : ℕ} {P Q : F[X]}

def shifts : Set F[X] :=
  {R | ∃ b j : ℕ, 1 ≤ b ∧ b ≤ 12 ∧ j + 11*b < 144 ∧ R = X^j * expand F b source}

def rows := Submodule.span F shifts

theorem shift (p : 1 ≤ b) (l : b ≤ 12) (sm : j+11*b < 144) :
    X^j * expand F b source ∈ rows :=
  Submodule.subset_span ⟨b,j,p,l,sm,rfl⟩

theorem scaled (K : F[X]) (low : K.natDegree + j + 11*b < 144)
    (pos : 1 ≤ b) (le : b ≤ 12) : X^j * (K * expand F b source) ∈ rows := by
  have eq : K = ∑ i ∈ range (K.natDegree+1), C (K.coeff i) * X^i :=
    (pack_back (Nat.lt_succ_self _)).symm
  rw [eq,Finset.sum_mul,mul_sum]
  apply Submodule.sum_mem
  intro i hi
  have sm := mem_range.mp hi
  have m := rows.smul_mem (K.coeff i) (shift (j:=j+i) pos le (by omega))
  rw [← C_mul',pow_add] at m
  convert m using 1
  ring

theorem early (small : i < 8) : X^i * core ∈ rows := by
  rw [linear,mul_add]
  have low := scaled (j:=i) (b:=1) (bezOne X) (by have := one_small; omega) (by decide) (by decide)
  rw [expand_one] at low
  exact rows.add_mem low (scaled _ (by have := two_small; omega) (by decide) (by decide))

theorem enough (sm : i < 141) : X^i * core ∈ rows := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases small : i < 8
    · exact early small
    have low := ih (i-8) (by omega) (by omega)
    have mid := ih (i-4) (by omega) (by omega)
    have l := shift (j:=i-8) (b:=1) (by decide) (by decide) (by omega)
    rw [expand_one,reduce] at l
    have t : X^i * core = X^(i-8)*core - X^(i-4)*core - X^(i-8)*(core*(1-X^4-X^8)) := by
      conv_lhs => rw [show i = i-8+8 by omega,pow_add]
      rw [show i-4 = (i-8)+4 by omega,pow_add]
      ring
    rw [t]
    exact rows.sub_mem (rows.sub_mem low mid) l

theorem all_small (K : F[X]) (low : K.natDegree < 141) : K*core ∈ rows := by
  have eq : K = ∑ i ∈ range 141, C (K.coeff i)*X^i := (pack_back low).symm
  rw [eq,Finset.sum_mul]
  apply Submodule.sum_mem
  intro i hi
  rw [mul_assoc,C_mul']
  exact rows.smul_mem _ (enough (mem_range.mp hi))

end Modular

end Demo

end
end LocalXII
