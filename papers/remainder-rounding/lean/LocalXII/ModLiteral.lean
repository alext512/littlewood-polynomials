import LocalXII.ModRank

namespace LocalXII
open Polynomial Finset SignReserve
noncomputable section

namespace Demo
open scoped Classical

namespace Modular
variable {b j i : ℕ} {P Q : F[X]}

def row (b j : ℕ) (i : Fin 144) : F :=
  if j ≤ i.val then if b ∣ i.val-j then (mask ((i.val-j)/b):F) else 0 else 0

def raw : Set (Fin 144 → F) :=
  {u | ∃ b j : ℕ, 1 ≤ b ∧ b ≤ 12 ∧ j + 11*b < 144 ∧ u = row b j}

theorem shift_read (p : 0 < b) :
    output 144 (X^j * expand F b source) = row b j := by
  funext i
  change (X^j * expand F b source).coeff i.val = _
  rw [coeff_X_pow_mul',coeff_expand p,source,SignReserve.lifts,coeff_map,by_index]
  rfl

theorem raw_eq : output 144 '' shifts = raw := by
  ext u
  constructor
  · rintro ⟨_,⟨b,j,p,l,s,rfl⟩,rfl⟩
    exact ⟨b,j,p,l,s,shift_read p⟩
  · rintro ⟨b,j,p,l,s,rfl⟩
    exact ⟨_,⟨b,j,p,l,s,rfl⟩,shift_read p⟩

theorem out_inj : Function.Injective ((output 144).comp mulCore) := by
  intro u v eq
  have sm (w : Fin 141 → F) : (mulCore w).natDegree < 144 := by
    apply (in_rows.mp ?_).1
    rw [span_core]
    exact ⟨w,rfl⟩
  apply inj
  exact (insert_output (sm u)).symm.trans
    ((congrArg (insertPoly 144) eq).trans (insert_output (sm v)))

theorem rank_test :
    (∑ b ∈ Icc 1 12, (144-11*b)) = (870:ℕ) ∧
    Module.finrank F (Submodule.span F raw) = 141 ∧
    Module.finrank F (Fin 144 → F) - Module.finrank F (Submodule.span F raw) = 3 := by
  have rk : Module.finrank F (Submodule.span F raw) = 141 := by
    rw [← raw_eq,← Submodule.map_span,← show rows = Submodule.span F shifts by rfl,
      span_core,← LinearMap.range_comp,LinearMap.finrank_range_of_inj out_inj]
    simp
  exact ⟨by decide,rk,by rw [rk]; simp⟩

end Modular

end Demo

end
end LocalXII
