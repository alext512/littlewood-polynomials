import Arithmetic.DenseDivision
import Arithmetic.FixedClass

/-! Test both binary conditions at once via the remainder by PV, then
perform the integral reflection check, also at high representatives. -/
namespace Arithmetic.Machine
open Finset Polynomial

variable {p v g q : Vec} {P V G Q : ℤ[X]} {n : ℕ}

def allZero (q : Vec) : Bool := decide (∀ i ∈ range q.length, entry q i = 0)
def allEven (q : Vec) : Bool := decide (∀ i ∈ range q.length, (entry q i : ZMod 2) = 0)

def binary (n : ℕ) (p v g : Vec) : Bool :=
  allEven (remVec (minus (times p g) (constWord n)) (times p v))

def reflected (n : ℕ) (p v g : Vec) : Bool :=
  allZero (remVec (minus (times (single (index g)) g)
    (times (single (n-1-index p)) (flipVec g))) v)

def admissible (n : ℕ) (r : Bool) (p v g : Vec) : Bool :=
  binary n p v g && (!r || reflected n p v g)

theorem Encodes.allZero_iff (h : Encodes q Q) : allZero q = true ↔ Q = 0 := by
  rw [allZero,decide_eq_true_iff]
  constructor
  · intro he
    ext i
    rw [coeff_zero]
    by_cases hi : i < q.length
    · exact (h i).symm.trans (he i (mem_range.mpr hi))
    exact h.beyond (le_of_not_gt hi)
  rintro rfl i _
  rw [h,coeff_zero]

theorem Encodes.allEven_iff (h : Encodes q Q) : allEven q = true ↔ Q.map modTwo = 0 := by
  rw [allEven,decide_eq_true_iff]
  constructor
  · intro he
    ext i
    rw [coeff_map,coeff_zero]
    by_cases hi : i < q.length
    · rw [← h]
      exact he i (mem_range.mpr hi)
    rw [h.beyond (le_of_not_gt hi),map_zero]
  intro hQ i _
  have := congrArg (fun A => Polynomial.coeff A i) hQ
  simp only [coeff_map,coeff_zero] at this
  rw [h]
  exact this

theorem single_parity :
    Parity n P V G ↔ (P*V).map modTwo ∣ (P*G - ones ℤ n).map modTwo := by
  have he : (ones ℤ n).map modTwo = ones (ZMod 2) n := by
    rw [← word_const,word_map]
    simp only [map_one,word_const]
  rw [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_mul,he]
  constructor
  · rintro ⟨Q,hq,hv⟩
    rw [hq,← mul_sub]
    exact mul_dvd_mul_left _ hv
  rintro ⟨T,ht⟩
  refine ⟨G.map modTwo - V.map modTwo * T,?_,?_⟩
  · rw [mul_sub,← mul_assoc,← ht,sub_sub_cancel]
  rw [sub_sub_cancel]
  exact dvd_mul_right _ _

theorem binary_iff (ep : Encodes p P) (ev : Encodes v V) (eg : Encodes g G)
    (hp : P.Monic) (hv : V.Monic) (n : ℕ) :
    binary n p v g = true ↔ Parity n P V G := by
  have hu := ((ep.times eg).minus (constWord_spec n)).remVec (ep.times ev) (hp.mul hv)
  rw [binary,hu.allEven_iff,map_modByMonic _ (hp.mul hv),
    modByMonic_eq_zero_iff_dvd ((hp.mul hv).map modTwo),single_parity]

theorem reflected_iff (ep : Encodes p P) (ev : Encodes v V) (eg : Encodes g G)
    (hv : V.Monic) (n : ℕ) :
    reflected n p v g = true ↔ ClassMirror V G (n-1-P.natDegree) := by
  have hu := (((single_spec G.natDegree).times eg).minus
    ((single_spec (n-1-P.natDegree)).times eg.flipVec_spec)).remVec ev hv
  rw [reflected,ep.index_eq,eg.index_eq,hu.allZero_iff,modByMonic_eq_zero_iff_dvd hv]
  rfl

theorem admissible_iff (ep : Encodes p P) (ev : Encodes v V) (eg : Encodes g G)
    (hp : P.Monic) (hv : V.Monic) (n : ℕ) (r : Bool) :
    admissible n r p v g = true ↔ Admissible n r P V G := by
  cases r <;> simp [admissible,Admissible,binary_iff ep ev eg hp hv,reflected_iff ep ev eg hv]

end Arithmetic.Machine
