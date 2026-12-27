import LocalXII.BinaryBus

namespace LocalXII
open Polynomial Finset Arithmetic
noncomputable section

namespace Circuit
open Compression
open scoped Classical
variable {B : Type} [CommRing B] {ι κ τ α : Type} {s m D n j e a b R : ℕ}

def geometric (x : B) (m : ℕ) := ∑ i ∈ range m, x^i

theorem join_geom (x : B) (a b : ℕ) :
    geometric x (a+b) = geometric x a + x^a * geometric x b := by
  rw [geometric,geometric,geometric,sum_range_add,mul_sum]
  simp only [pow_add]

theorem half_geom (x : B) (m : ℕ) :
    geometric x m = (geometric x (m/2) + x^(m/2)*geometric x (m/2)) +
      (x^(m/2)*x^(m/2)) * (if m%2 = 0 then 0 else 1) := by
  rw [← join_geom,← pow_add]
  conv_lhs =>
    rw [show m = m/2+m/2+m%2 by omega,join_geom]
  by_cases h : m%2 = 0
  · simp [geometric,h]
  · simp [geometric,show m%2 = 1 by omega]

/-- The order-one circuit uses just X and the constant one. -/
def geometricProgram (e m : ℕ) :=
  tower (B:=B) (by decide : 0 < 1) false (fun _ => true) e m

theorem geometric_budget (e m : ℕ) : Gates (geometricProgram (B:=B) e m) (e*6) :=
  tower_cost _ _ _ _ _

theorem geometric_exact (x : B) (h : m < 2^e) :
    let a := geometricProgram e m (fun b => if b then 1 else x)
    a none = x^m ∧ ∀ r : Fin 1, a (some r) = geometric x m := by
  induction e generalizing m with
  | zero =>
    have : m = 0 := by simpa using h
    simp [geometricProgram,tower,initial,this,geometric]
  | succ e ih =>
    rw [pow_succ] at h
    obtain ⟨pow₀,cells⟩ := ih (m:=m/2) ((Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr h)
    unfold geometricProgram at *
    simp only [tower,recombine,wave,external,power,phase,square,Sum.elim_inl,Sum.elim_inr,
      pow₀,cells,Bool.false_eq_true,if_false,if_true]
    constructor
    · rw [← pow_add]
      split
      · rw [mul_one,show m/2+m/2=m by omega]
      · rw [← pow_succ,show m/2+m/2+1=m by omega]
    · intro r
      exact (half_geom x m).symm

def raisedAt (x : B) (n i : ℕ) :=
  geometricProgram (Spec.digits n) i (fun b => if b then 1 else x) none
def runAt (x : B) (n i : ℕ) :=
  geometricProgram (Spec.digits n) i (fun b => if b then 1 else x) (some 0)

theorem compact (x : B) (h : a ≤ n) :
    raisedAt x n a = x^a ∧ runAt x n a = geometric x a := by
  have large : 2*n < 2^Spec.digits n := Nat.lt_pow_succ_log_self (by decide) _
  have g := geometric_exact x (show a < 2^Spec.digits n by omega)
  exact ⟨g.1,g.2 0⟩

end Circuit

end
end LocalXII
