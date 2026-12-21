import Sw.ChainUnits
import Sw.Trace

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Conjugates
open Edge

variable {p j d e n t i : ℕ} {A B : ℤ[X]} {ζ : ℂ}

def orbit (d : ℕ) (A : ℤ[X]) : ℤ[X] :=
  ∏ i ∈ unitsBelow d, A.comp (X^i)

theorem reindex (pd : 0 < d) (prim : IsPrimitiveRoot ζ d) (g : ℂ → ℂ) :
    ∏ i ∈ unitsBelow d, g (ζ^i) = ∏ w ∈ primitiveRoots d ℂ, g w := by
  haveI : NeZero d := ⟨pd.ne'⟩
  apply prod_bij (fun i _ => ζ^i)
  · intro i hi
    exact (mem_primitiveRoots pd).mpr (prim.pow_of_coprime _ (mem_filter.mp hi).2.symm)
  · exact fun _ h _ k e => prim.pow_inj (mem_range.mp (mem_filter.mp h).1)
      (mem_range.mp (mem_filter.mp k).1) e
  · intro w hw
    obtain ⟨i,hi,e,h⟩ := prim.isPrimitiveRoot_iff.mp ((mem_primitiveRoots pd).mp hw)
    exact ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,e.symm⟩,h⟩
  · exact fun _ _ => rfl

theorem orbit_at (pd : 0 < d) (prim : IsPrimitiveRoot ζ d) (A : ℤ[X]) :
    aeval ζ (orbit d A) = value d A := by
  rw [orbit,map_prod,value,←reindex pd prim (fun w => aeval w A)]
  apply prod_congr rfl
  intro i _
  rw [aeval_comp,map_pow,aeval_X]

def remainder (d : ℕ) (A : ℤ[X]) := orbit d A %ₘ phi d

theorem remainder_at (pd : 0 < d) (prim : IsPrimitiveRoot ζ d) (A : ℤ[X]) :
    aeval ζ (remainder d A) = value d A := by
  have z := (point pd prim).mp (dvd_refl _)
  rw [remainder,modByMonic_eq_sub_mul_div,map_sub,map_mul,z,zero_mul,sub_zero,orbit_at pd prim]
  exact cyclotomic.monic d ℤ

end Conjugates

end
end Shortest.Frequency
