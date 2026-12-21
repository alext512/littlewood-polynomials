import Sw.Waves
import Sw.PlainPoint

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Symmetry
namespace Spectrum

variable {d n k : ℕ} {u : Seq ℂ} {z : ℂ} {P Q : ℂ[X]} {S : Submodule ℂ (Seq ℂ)}

variable {s : Frame} {f : Tag → ℕ}

theorem roots_wave {v : Tag} (hv : v ∈ s.tests) (hz : IsPrimitiveRoot z (idx v))
    {i : ℕ} (hi : i < f v) (k : ℕ) :
    act (rootsPoly s k f) (wave z i) = 0 := by
  apply act_kill (A:=factor v^f v) (dvd_mul_of_dvd_right
    (dvd_prod_of_mem (fun w => factor w ^ f w) hv) _)
  rw [←agrees,Polynomial.map_pow,factor,phi,map_cyclotomic,phi_split (idx_pos hv)]
  have d := dvd_prod_of_mem (fun z : ℂ => (X-C z)^f v) ((mem_primitiveRoots (idx_pos hv)).mpr hz)
  obtain ⟨A,hA⟩ := d
  rw [hA,mul_comm,map_mul,Module.End.mul_apply,map_pow,←step,killed z hi,map_zero]

theorem span_iff : u ∈ listSpace s k f ↔ act (rootsPoly s k f) u = 0 := by
  refine ⟨?_,span_forward⟩
  have b : listSpace s k f ≤ LinearMap.ker (aeval jump ((rootsPoly s k f).map (Int.castRingHom ℂ))) := by
    refine Submodule.span_le.mpr ?_
    intro w hw
    rw [SetLike.mem_coe,LinearMap.mem_ker,agrees]
    rcases hw with ⟨i,hi,rfl⟩|⟨v,hv,z,hz,i,hi,rfl⟩
    · exact act_kill (dvd_mul_of_dvd_left (by simp [delta] : delta 1 ^ k ∣ (X-1)^k) _) (power_order hi)
    exact roots_wave hv hz hi k
  intro h
  rw [←agrees]
  exact LinearMap.mem_ker.mp (b h)

def restrict (n : ℕ) : Seq ℂ →ₗ[ℂ] (Fin n → ℂ) where
  toFun w i := w i.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem finite_span {a : Seq ℝ}
    (h : ∃ U : Seq ℝ, (∀ i < n, U i = a i) ∧ act (rootsPoly s k f) U = 0) :
    (fun i : Fin n => (a i:ℂ)) ∈ Submodule.span ℂ ((restrict n) '' sources s k f) := by
  obtain ⟨U,e,t⟩ := h
  have u : lift U ∈ listSpace s k f := by
    rw [span_iff,lift_op,t]; funext i; simp [lift]
  rw [←Submodule.map_span]
  exact ⟨lift U,u,by funext i; exact congrArg Complex.ofReal (e _ i.isLt)⟩

end Spectrum

end
end Shortest.Frequency
