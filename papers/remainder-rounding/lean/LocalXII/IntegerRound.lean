import LocalXII.CanonicalE
import LocalXII.BandJoin

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Direct
open SignReserve Schedule Compression
open scoped Classical
open Cost
variable {d n k D s q v r u i : ℕ} {H F V : ℤ[X]} {A B : ℝ[X]} {m g : ℕ → ℕ} {mode : Option ℤ}

def scaledBy (q : ℕ) (Z : ℤ[X]) (A : ℝ[X]) :=
  ∀ i, (Z.coeff i:ℝ) = (q:ℝ)*A.coeff i

theorem scaledBy.eq (h : scaledBy q F A) : F.map toReal = C (q:ℝ) * A := by
  ext i
  rw [coeff_map,coeff_C_mul]
  exact h i

theorem scaledBy.of_eq (h : F.map toReal = C (q:ℝ) * A) : scaledBy q F A := by
  intro i
  have t := congrArg (fun Z : ℝ[X] => Z.coeff i) h
  simp only [coeff_map,coeff_C_mul] at t
  exact t

theorem written_scaled (h : Scales q A) : ∃ Z : ℤ[X], scaledBy q Z A := by
  choose z hz using h
  refine ⟨pack (A.natDegree+1) z,fun i => ?_⟩
  rw [Compression.site]
  split
  next hi => exact hz i
  next hi => rw [coeff_eq_zero_of_natDegree_lt (by omega : A.natDegree < i)]; simp

theorem size_scaled (b : Height u A) (s : scaledBy q F A) (le : q ≤ 2^v) :
    Bits (v+u) F := by
  intro i
  rw [s.eq,coeff_C_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),pow_add]
  exact mul_le_mul (by exact_mod_cast le) (b i) (abs_nonneg _) (by positivity)

def nearest (q : ℕ) (j : ℤ) := (2*j + q) / (2*(q:ℤ))

theorem nearest_eq {j : ℤ} {x : ℝ} (pq : 0 < q) (e : (j:ℝ) = q*x) :
    nearest q j = ⌊x+1/2⌋ := by
  have h : (0:ℤ) < 2*q := by omega
  have lo : 2*q * nearest q j ≤ 2*j+q :=
    by rw [mul_comm]; exact Int.ediv_mul_le _ h.ne'
  have hi : 2*j+q < 2*q * (nearest q j + 1) := by
    have r := Int.ediv_add_emod (2*j+q) (2*q)
    have t := Int.emod_lt_of_pos (2*j+q) h
    rw [mul_add,mul_one]
    unfold nearest
    omega
  have l : 2*(q:ℝ)*(nearest q j:ℝ) ≤ 2*j+q := by exact_mod_cast lo
  have z : 2*(j:ℝ)+q < 2*q * ((nearest q j:ℝ)+1) := by exact_mod_cast hi
  rw [e] at l z
  symm
  rw [Int.floor_eq_iff]
  constructor
  · exact le_of_mul_le_mul_left (by linarith) (by exact_mod_cast pq : (0:ℝ) < q)
  · exact lt_of_mul_lt_mul_left (by linarith) (Nat.cast_nonneg (α:=ℝ) q)

def readRound (q n : ℕ) (F : ℤ[X]) := wordPoly ℤ n fun i => nearest q (F.coeff i)

theorem readRound_eq (pq : 0 < q) (e : scaledBy q F A) :
    readRound q n F = closeTo n A := by
  have f : (fun i => nearest q (F.coeff i)) = fun i => ⌊A.coeff i + 1/2⌋ :=
    funext fun _ => nearest_eq pq (e _)
  rw [readRound,closeTo,f]

end Direct

end
end LocalXII
