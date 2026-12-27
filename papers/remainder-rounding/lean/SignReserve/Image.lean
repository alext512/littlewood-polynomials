import SignReserve.Grid

namespace SignReserve
open Finset Polynomial

/-- Zero extension in the power basis. -/
def pad {r : ℕ} (x : ZV r) (i : ℕ) : ℤ := if hi : i < r then x ⟨i,hi⟩ else 0

variable {L G : ℤ[X]} {d r q w : ℕ}

theorem pad_sum {t : ℕ} {V : ℕ → ZV t} (size : r ≤ w) (x : ZV r) :
    ∑ i ∈ range w, pad x i • V i = ∑ i : Fin r, x i • V i.val := by
  rw [← sum_subset (range_mono size) (fun i _ hi => by simp [pad,mt mem_range.mpr hi]),
    ← Fin.sum_univ_eq_sum_range]
  simp only [pad,dif_pos (Fin.isLt _)]

theorem move_relation (g : GcdOf L d G) (h : Signed L d)
    (pr : q.Prime) (lo : d < q) (u a : ℕ)
    (z : ℕ → ℤ) (zero : ∑ i ∈ range w, z i • column G i = 0) :
    ∑ i ∈ range w, z i • column G (grid q u a i) = 0 := by
  have eq := congrArg toR zero
  simp only [toR_sum,toR_zero,toR_smul] at eq
  have flat : ∑ i ∈ range w, (z i : ℝ) • realCol (column G) (grid q 0 0 i) = 0 := by
    simpa only [realCol,grid,zero_add,pow_zero,mul_one] using eq
  have k := (grid_kernel g h pr lo 0 0 w (fun i => (z i:ℝ))).mp flat
  apply toR_inj
  simp only [toR_sum,toR_zero,toR_smul]
  exact (grid_kernel g h pr lo u a w (fun i => (z i:ℝ))).mpr k

/-- The first r sites are an integral basis for this particular image.
The image can be a proper sublattice of the original power basis. -/
theorem first_block (g : GcdOf L d G) (h : Signed L d)
    (pr : q.Prime) (lo : d < q) (u a : ℕ) (size : G.natDegree ≤ w)
    (z : Fin w → ℤ) :
    ∃ c : ZV G.natDegree,
      ∑ i, c i • column G (block _ q u a i) =
        ∑ i, z i • column G (grid q u a i) := by
  let f := pad z
  let c := ∑ i ∈ range w, f i • column G i
  have eq : ∑ i ∈ range w, pad c i • column G i = c :=
    (pad_sum size c).trans (basis_start g c)
  have zero : ∑ i ∈ range w, (pad c i-f i) • column G i = 0 := by
    simp only [sub_smul,sum_sub_distrib,eq]
    exact sub_self _
  have E := move_relation g h pr lo u a _ zero
  simp only [sub_smul,sum_sub_distrib,sub_eq_zero] at E
  let V := fun i => column G (grid q u a i)
  exact ⟨c,(pad_sum (V:=V) size c).symm.trans (E.trans (pad_sum (V:=V) le_rfl z))⟩

end SignReserve
