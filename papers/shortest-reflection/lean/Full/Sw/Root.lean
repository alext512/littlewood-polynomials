import Sw.Cycle
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval

/-! The product over primitive p-th roots is an ordinary integer.
A weighted trace extracts it as a single folded coefficient. -/
namespace Shortest.Edge
open Polynomial Finset Rays
noncomputable section

def nz (p : ℕ) := (range p).erase 0

def test (p : ℕ) (F : ℤ[X]) : ℤ[X] := ∏ i ∈ nz p, F.comp (X^i)

def value (p : ℕ) (F : ℤ[X]) : ℂ := ∏ z ∈ primitiveRoots p ℂ, aeval z F

variable {p i : ℕ} {z : ℂ}

theorem count (hp : Nat.Prime p) : (nz p).card = p-1 := by
  rw [nz,card_erase_of_mem (mem_range.mpr hp.pos),card_range]

theorem root_at (hp : Nat.Prime p) (hz : IsPrimitiveRoot z p) (hi : i ∈ nz p) :
    IsPrimitiveRoot (z^i) p := by
  have ⟨ne,lt⟩ := mem_erase.mp hi
  exact hz.pow_of_coprime _ (Nat.coprime_of_lt_prime (Nat.pos_of_ne_zero ne)
    (mem_range.mp lt) hp).symm

theorem reindex (hp : Nat.Prime p) (hz : IsPrimitiveRoot z p) (g : ℂ → ℂ) :
    ∏ i ∈ nz p, g (z^i) = ∏ w ∈ primitiveRoots p ℂ, g w := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  apply prod_bij (fun i _ => z^i)
  · exact fun _ h => (mem_primitiveRoots hp.pos).mpr (root_at hp hz h)
  · exact fun _ h _ k e => hz.pow_inj (mem_range.mp (mem_erase.mp h).2)
      (mem_range.mp (mem_erase.mp k).2) e
  · intro w hw
    obtain ⟨i,hi,e,h⟩ := hz.isPrimitiveRoot_iff.mp ((mem_primitiveRoots hp.pos).mp hw)
    have ne : i ≠ 0 := by
      rintro rfl
      have ha : p=1 := by simpa [Nat.Coprime] using e
      exact hp.ne_one ha
    exact ⟨i,mem_erase.mpr ⟨ne,mem_range.mpr hi⟩,h⟩
  · exact fun _ _ => rfl

theorem test_at (hp : Nat.Prime p) (hz : IsPrimitiveRoot z p) (F : ℤ[X]) :
    aeval z (test p F) = value p F := by
  rw [test,map_prod,value,←reindex hp hz (fun w => aeval w F)]
  apply prod_congr rfl
  intro i _
  rw [aeval_comp,map_pow,aeval_X]

theorem full (hz : IsPrimitiveRoot z p) (j : ℕ) :
    ∑ i ∈ range p, (z^i)^j = if j%p=0 then (p:ℂ) else 0 := by
  have e (i : ℕ) : (z^i)^j = (z^j)^i := by rw [←pow_mul,←pow_mul,mul_comm]
  simp only [e]
  split
  next h =>
    rw [(hz.pow_eq_one_iff_dvd j).mpr (Nat.dvd_of_mod_eq_zero h)]
    simp
  next h =>
    have ne : z^j - 1 ≠ 0 := sub_ne_zero.mpr fun hj =>
      h (Nat.mod_eq_zero_of_dvd ((hz.pow_eq_one_iff_dvd j).mp hj))
    apply mul_right_cancel₀ ne
    rw [geom_sum_mul,←pow_mul,mul_comm,pow_mul,hz.pow_eq_one,one_pow,sub_self,zero_mul]

theorem read (hz : IsPrimitiveRoot z p) (F : ℤ[X]) :
    ∑ i ∈ range p, aeval (z^i) F = (p:ℂ) * slot p 0 F := by
  induction F using Polynomial.induction_on' with
  | add a b ha hb =>
    simp only [map_add,sum_add_distrib,Int.cast_add,ha,hb,mul_add]
  | monomial n a =>
    rw [read_one]
    simp only [←C_mul_X_pow_eq_monomial,map_mul,aeval_C,map_pow,aeval_X]
    change (∑ i ∈ range p, (a:ℂ)*(z^i)^n) = _
    rw [←mul_sum,full hz]
    split <;> simp [mul_comm]

end
end Shortest.Edge
