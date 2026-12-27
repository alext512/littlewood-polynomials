import XII.BinaryRun

/-! Reduction modulo four to integer parity checks and elimination over the two-element field. -/
namespace XII.Binary
open Finset Filter Polynomial Arithmetic
open scoped Topology
section

variable {d n k : ℕ}

theorem reduce_four (x y : ℤ) :
    (x - 2*y) % 4 = 0 ↔ x % 2 = 0 ∧ modTwo y = modTwo (x/2) := by
  conv_rhs => rhs; rw [← sub_eq_zero,← _root_.map_sub]
  change _ ↔ _ ∧ (((y - x/2:ℤ):ZMod 2) = 0)
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  norm_num
  omega

def bitVector (u : Fin d → Bool) : Fin d → ZMod 2 := fun j => if u j then 1 else 0

theorem bit_surjective : Function.Surjective (bitVector (d:=d)) := by
  intro u
  refine ⟨fun i => decide (u i = 1),?_⟩
  funext i
  rcases bit (u i) with h|h <;> simp [bitVector,h]

theorem bit_coeff (u : Fin d → Bool) (j : Fin d) : modTwo ((bitPoly u).coeff j.val) = bitVector u j := by
  rw [bitPoly,word_coeff _ j.isLt,dif_pos j.isLt]
  simp [bitVector]

def fromInt (d : ℕ) (b : ℕ → ℤ) (A : ℕ → ℕ → ℤ) : Rows d :=
  ⟨fun i j => modTwo (A i j),fun i => modTwo (b i / 2)⟩

theorem fromInt_value (b : ℕ → ℤ) (A : ℕ → ℕ → ℤ) (i : Fin d) (u : Fin d → Bool) :
    value (fromInt d b A) i (bitVector u) =
      modTwo (∑ j ∈ range d, (bitPoly u).coeff j * A i j) := by
  rw [← Fin.sum_univ_eq_sum_range,_root_.map_sum]
  exact sum_congr rfl fun j _ => by
    rw [_root_.map_mul,bit_coeff,mul_comm]
    rfl

/-- Only user-provided integers enter this finite Boolean test. -/
def eliminate (d : ℕ) (b : ℕ → ℤ) (A : ℕ → ℕ → ℤ) : Bool :=
  decide (∀ i < d, b i % 2 = 0) && accept (fromInt d b A)

theorem eliminate_iff (d : ℕ) (b : ℕ → ℤ) (A : ℕ → ℕ → ℤ) :
    eliminate d b A = true ↔ ∃ u : Fin d → Bool, ∀ i < d,
      (b i - 2*∑ j ∈ range d, (bitPoly u).coeff j * A i j) % 4 = 0 := by
  rw [eliminate,Bool.and_eq_true,decide_eq_true_eq,accept_iff]
  constructor
  · rintro ⟨hh,x,hx⟩
    obtain ⟨u,rfl⟩ := bit_surjective x
    refine ⟨u,fun i hi => (reduce_four _ _).mpr ⟨hh _ hi,?_⟩⟩
    have hu := hx ⟨i,hi⟩
    rw [fromInt_value] at hu
    exact hu
  rintro ⟨u,hu⟩
  refine ⟨fun i hi => ((reduce_four _ _).mp (hu _ hi)).1,bitVector u,fun i => ?_⟩
  rw [fromInt_value]
  exact ((reduce_four _ _).mp (hu i i.isLt)).2

end
end XII.Binary
