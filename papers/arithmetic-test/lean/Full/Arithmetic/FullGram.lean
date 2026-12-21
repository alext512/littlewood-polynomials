import Arithmetic.GramEntries
import Arithmetic.InverseSquares
import Arithmetic.GridRows

/-! Specialization of the Gram matrix to the full list used to
prescribe all the lift data in §14. -/
namespace Arithmetic.Legendre
open Polynomial Finset Filter
open scoped ComplexConjugate Classical
noncomputable section

abbrev Index (m k : ℕ) := Grid.Wave m k (k+1) (extra m k)

variable {m n k b o D : ℕ}

def root (t : Index m k) : ℂ := t.2.2.val
def level (t : Index m k) : ℕ := t.2.1.val

def mode (b o : ℕ) (t : Index m k) := column b o (root t) (level t)

def gram (m k b o : ℕ) : Matrix (Index m k) (Index m k) ℂ :=
  fun i j => entry b o (root i) (root j) (level i) (level j)

theorem index_pos (i : Index m k) : 0 < i.1.val := by
  rcases mem_insert.mp i.1.property with he|he
  · rw [he]; decide
  · exact (powers_primePow he).pos

theorem primitive (i : Index m k) : IsPrimitiveRoot (root i) i.1.val :=
  (mem_primitiveRoots (index_pos i)).mp i.2.2.property

theorem index_inj (i j : Index m k) : root i = root j ∧ level i = level j ↔ i = j := by
  refine ⟨?_,by rintro rfl; exact ⟨rfl,rfl⟩⟩
  rintro ⟨hz,he⟩
  have hp := primitive i
  rw [hz] at hp
  have hd : i.1 = j.1 := Subtype.ext (hp.unique (primitive j))
  obtain ⟨d,r,z⟩ := i
  obtain ⟨e,s,w⟩ := j
  change d = e at hd
  subst e
  have hr : r = s := Fin.ext he
  have hw : z = w := Subtype.ext hz
  rw [hr,hw]

theorem index_order (hm : Regular m) (hk : k ≤ cap m) (i : Index m k) :
    i.1.val ≤ m^5 := by
  rcases mem_insert.mp i.1.property with he|he
  · rw [he]; exact one_le_pow₀ (by have := hm.ge; omega)
  · exact extra_le hm.room.1 hm.room.2.1 hk he

theorem level_le (i : Index m k) : level i ≤ k := by
  have he := i.2.1.isLt
  change level i < Grid.depth m k (k+1) i.1.val at he
  rw [Grid.depth] at he
  split_ifs at he <;> have := mult_le m k i.1.val <;> omega

theorem index_level (hm : Regular m) (hk : k ≤ cap m) (i : Index m k) :
    level i ≤ m^5 :=
  (level_le i).trans (hk.trans ((cap_size hm.ge).trans
    (Nat.pow_le_pow_right (by have := hm.ge; omega) (by decide))))

theorem gram_error (hm : Regular m) (hk : k ≤ cap m) (hb : 0 < b) (ho : o ≤ 1)
    (i j : Index m k) :
    ‖(gram m k b o - 1) i j‖ ≤ gramCost (m^5) / b := by
  have he := entry_estimate (index_level hm hk i) (index_level hm hk j) hb ho
    (index_pos i) (index_pos j) (index_order hm hk i) (index_order hm hk j)
    (primitive i) (primitive j)
  simpa only [Matrix.sub_apply,Matrix.one_apply,gram,index_inj] using he

theorem gramCost_le (hm : 1 ≤ m) :
    gramCost (m^5) ≤ 384 * (m:ℝ)^30 := by
  have he : (1:ℝ) ≤ (m:ℝ)^5 := by exact_mod_cast one_le_pow₀ (n := 5) hm
  rw [gramCost,quadBound,Nat.cast_pow]
  calc _
      ≤ 3 * ((m:ℝ)^5)^2 * (8 * (2*(m:ℝ)^5)^4) := by gcongr; linarith
    _ = _ := by ring

theorem index_card (hm : Regular m) (hk0 : 0 < k) (hk : k ≤ cap m) :
    (Fintype.card (Index m k):ℝ) ≤ 42*(m:ℝ)^5 := by
  have hs := ordinary_roster hm.room hk0 hk (a := eps m) le_rfl ((eps_le hm.ge).trans (by norm_num))
  have ht := hs.move hs.sub (Subset.refl _)
  unfold Index
  rw [Grid.wave_card,Grid.row_card ht]
  exact (rows_fifth hm hk (Subset.refl _)).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (scale_pos (by have := hm.ge; omega)).le (scale_le m) 5) (by norm_num))

theorem gram_small (hm : Regular m) (hm' : 32768 ≤ m) (hk0 : 0 < k) (hk : k ≤ cap m)
    (hb : m^36 ≤ b) (ho : o ≤ 1) :
    SmallError (gram m k b o) (gramCost (m^5) / b) := by
  have hb' : 0 < b := (pow_pos (by omega : 0 < m) _).trans_le hb
  have hg : 0 ≤ gramCost (m^5) := by unfold gramCost quadBound; positivity
  refine ⟨by positivity,gram_error hm hk hb' ho,?_⟩
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  have he := mul_le_mul (index_card hm hk0 hk) (gramCost_le (by omega : 1 ≤ m))
    hg (by positivity)
  have hc : (m:ℝ)^36 ≤ b := by exact_mod_cast hb
  have hh : (32768:ℝ) ≤ m := by exact_mod_cast hm'
  linarith only [he,hc,mul_le_mul_of_nonneg_right hh
    (by positivity : 0 ≤ (m:ℝ)^35),pow_nonneg (Nat.cast_nonneg (α := ℝ) m) 35]

theorem thirty_two : ∀ᶠ m : ℕ in atTop, ∀ k b o, 0 < k → k ≤ cap m →
    m^36 ≤ b → o ≤ 1 →
    (∀ i j, ‖(gram m k b o - 1) i j‖ ≤ 384 * (2*scale m)^30 / b) ∧
    IsUnit (gram m k b o) ∧
    ‖((gram m k b o)⁻¹).mulVecLin.toContinuousLinearMap‖ ≤ 2 ∧
    ∀ x, ∑ i, ‖(((gram m k b o)⁻¹).mulVec x) i‖^2 ≤ 4 * ∑ i, ‖x i‖^2 := by
  filter_upwards [regular_eventually,eventually_ge_atTop 32768] with m hm hm'
  intro k b o hk0 hk hb ho
  have he := gram_small hm hm' hk0 hk hb ho
  refine ⟨?_,he.unit,he.opNorm,he.euclidean⟩
  intro i j
  refine (he.error i j).trans (div_le_div_of_nonneg_right
    ((gramCost_le (by omega : 1 ≤ m)).trans ?_) (by positivity))
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (by linarith [scale_half m] : (m:ℝ) ≤ 2*scale m) _) (by norm_num)

end
end Arithmetic.Legendre
