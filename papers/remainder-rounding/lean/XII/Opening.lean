import XII.Spectrum
import XII.Endpoints

/-! The power-sum interpretation and the two margins in the introductory sixth-root example. -/
namespace XII
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

variable {n k t d r : ℕ} {u v : ℕ → ℤ} {G : ℤ[X]} {z : ℂ}

/-- The two sums include the site 0 at power zero. -/
theorem Littlewood.balances (h : Littlewood n G) :
    (X-1)^k ∣ G ↔ ∀ j < k,
      ∑ i ∈ (range n).filter (fun i => G.coeff i = 1), (i:ℤ)^j =
      ∑ i ∈ (range n).filter (fun i => G.coeff i = -1), (i:ℤ)^j := by
  have he : Obstruction.polynomial n G.coeff = G := F167.on_sites h.1
  have hu : (X-1)^k ∣ G ↔ Obstruction.Order n G.coeff k := by
    rw [Symmetry.divisibility,he]
  rw [hu,Obstruction.Order]
  refine forall_congr' fun j => forall_congr' fun _ => ?_
  rw [Obstruction.moment,← sub_eq_zero (a:=∑ i ∈ (range n).filter
    (fun i => G.coeff i = 1), (i:ℤ)^j),sum_filter,sum_filter,← sum_sub_distrib]
  exact iff_of_eq (congrArg (fun x : ℤ => x = 0) (sum_congr rfl fun i hi => by
    rcases h.2 i (mem_range.mp hi) with hh|hh <;> simp [hh]))

def residue (n d r : ℕ) (u : ℕ → ℤ) := ∑ i ∈ (range n).filter (fun i => i%d = r), u i

theorem residue_transform (hd : 0 < d) (hz : z^d = 1) (u : ℕ → ℤ) (n : ℕ) :
    testAt n (fun i => (u i:ℂ)) z =
      testAt d (fun i => (residue n d i u:ℂ)) z := by
  have he : ∀ i ∈ range n, i%d ∈ range d := fun i _ => mem_range.mpr (Nat.mod_lt i hd)
  rw [testAt,testAt,← sum_fiberwise_of_maps_to (g:=fun i => i%d) he]
  refine sum_congr rfl fun j _ => ?_
  rw [residue,Int.cast_sum,sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [← (mem_filter.mp hi).2]
  exact congrArg (fun x : ℂ => (u i:ℂ) * x) (cycle_mod (cycles_pow hz) i).symm

theorem values_iff_residues (hd : 0 < d) :
    (∀ z : ℂ, z^d = 1 → aeval z (wordPoly ℤ n u) = aeval z (wordPoly ℤ n v)) ↔
      ∀ i < d, residue n d i u = residue n d i v := by
  constructor
  · intro he i hi
    let z := Complex.exp (2 * Real.pi * Complex.I / d)
    have hz : IsPrimitiveRoot z d := Complex.isPrimitiveRoot_exp _ hd.ne'
    have hh : (residue n d i u:ℂ) = residue n d i v := by
      apply mul_left_cancel₀ (by exact_mod_cast hd.ne' : (d:ℂ) ≠ 0)
      rw [← expand_one hd hz (fun j => (residue n d j u:ℂ)) hi,
        ← expand_one hd hz (fun j => (residue n d j v:ℂ)) hi]
      refine sum_congr rfl fun j _ => ?_
      have hw : ((z^j)⁻¹)^d = 1 := by rw [inv_pow,phase_period hz.pow_eq_one,inv_one]
      have ht := he _ hw
      rw [test_int,test_int,residue_transform hd hw u n,residue_transform hd hw v n] at ht
      rw [ht]
    exact_mod_cast hh
  intro he z hz
  rw [test_int,test_int,residue_transform hd hz u n,residue_transform hd hz v n]
  exact sum_congr rfl fun i hi => by dsimp only; rw [he i (mem_range.mp hi)]

theorem residue_margin (ht : 0 < t) (hd : d ∣ t) (r n : ℕ) (u : ℕ → ℤ) :
    residue n d r u = ∑ j ∈ (range t).filter (fun j => j%d = r), residue n t j u := by
  have he : ∀ i ∈ (range n).filter (fun i => i%d = r),
      i%t ∈ (range t).filter (fun j => j%d = r) :=
    fun i hi => mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt i ht),by
      rw [Nat.mod_mod_of_dvd _ hd,(mem_filter.mp hi).2]⟩
  rw [residue,← sum_fiberwise_of_maps_to (g:=fun i => i%t) he]
  refine sum_congr rfl fun j hj => ?_
  apply sum_congr _ (fun _ _ => rfl)
  ext i
  simp only [mem_filter]
  constructor
  · exact fun h => ⟨h.1.1,h.2⟩
  rintro ⟨hi,hh⟩
  exact ⟨⟨hi,by rw [← Nat.mod_mod_of_dvd i hd,hh,(mem_filter.mp hj).2]⟩,hh⟩

/-- Two length-six sign vectors with the same two margins and different six-column data. -/
theorem sixth_root_margins :
    ∃ u v : ℕ → ℤ, (∀ i < 6, (u i = 1 ∨ u i = -1) ∧ (v i = 1 ∨ v i = -1)) ∧
      (∀ i < 2, residue 6 2 i u = residue 6 2 i v) ∧
      (∀ i < 3, residue 6 3 i u = residue 6 3 i v) ∧
      ¬(∀ z : ℂ, z^6 = 1 → aeval z (wordPoly ℤ 6 u) = aeval z (wordPoly ℤ 6 v)) := by
  refine ⟨fun i => if i < 2 ∨ i = 5 then 1 else -1,fun i => if i < 3 then -1 else 1,?_⟩
  rw [values_iff_residues (by decide : 0 < 6)]
  decide

end
end XII
