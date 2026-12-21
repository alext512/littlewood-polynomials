import Sw.PoleValue

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Poles
open Symmetry Spectrum

variable {L n k q d e p i j b t G D h : ℕ} {u v a : Seq ℂ}
  {m μ : ℕ → ℕ} {s : Finset ℕ} {z w : ℂ} {P Q : ℂ[X]} {A B F T : ℤ[X]} {H : ℝ}

theorem signal_range (P : ℂ[X]) (v : Seq ℂ) (len : P.natDegree < n) :
    aeval jump P v 0 = ∑ i ∈ range n, P.coeff i * v i := by
  rw [signal]
  simp only [zero_add]
  refine sum_subset (fun j hj => mem_range.mpr ((le_natDegree_of_ne_zero
    (mem_support_iff.mp hj)).trans_lt len)) ?_
  intro j _ hj
  rw [not_mem_support_iff.mp hj,zero_mul]

def cofactor (F : ℤ[X]) (n : ℕ) :=
  ∑ i ∈ Icc (n+1) (cast F).natDegree, (X:ℤ[X])^(i-(n+1)) * C (F.coeff i)

theorem cofactor_val (F : ℤ[X]) (n : ℕ) (z : ℂ) :
    aeval z (cofactor F n) = (cast F /ₘ (X-C z)).coeff n := by
  rw [cofactor,map_sum,coeff_divByMonic_X_sub_C]
  exact sum_congr rfl fun i _ => by
    rw [map_mul,map_pow,aeval_X,aeval_C,cast,coeff_map]; rfl

theorem integral_deleted (d b : ℕ) (F : ℤ[X]) (whole : Integral (top d b F u)) :
    ∃ B : ℤ[X], ∀ z, aeval jump (deleted d b F z) u 0 = aeval z B := by
  choose v hv using whole
  let m := (cast (phi d)).natDegree + 1
  refine ⟨∑ i ∈ range m, cofactor (phi d) i * C (v i),fun z => ?_⟩
  have cap : (removed d z).natDegree < m :=
    lt_of_le_of_lt (natDegree_le_natDegree (degree_divByMonic_le _ _)) (Nat.lt_succ_self _)
  rw [deleted_run,signal_range _ _ cap,map_sum]
  exact sum_congr rfl fun i _ => by rw [map_mul,cofactor_val,aeval_C,hv]; rfl

end Poles

end
end Shortest.Frequency
