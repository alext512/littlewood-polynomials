import XII.Columns
import XII.Energy

/-! The single-remainder bound n C(n) and signed column heights in the actual basis. -/
namespace XII
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

variable {n k i j d : ℕ} {r : Bool} {V H R : ℤ[X]} {c : ℝ}

def rank (n k : ℕ) := F167.rankB (raised n k)
def capCol (n k : ℕ) := F167.capC (rank n k) n
def digitBound (n k : ℕ) := n*capCol n k

def Size (u : ℕ) (H : ℤ[X]) : Prop := ∀ i, |H.coeff i| ≤ (u:ℤ)

theorem Range.col_pos (h : Range n k) : 0 < capCol n k := F167.cap_pos h.rank_pos _

theorem Range.ranks (h : Range n k) : (modulus n k).natDegree ≤ rank n k :=
  natDegree_le_of_dvd h.modulus_dvd h.monic_enlarged.ne_zero

theorem Range.unit (h : Range n k) : UnitRoots ((modulus n k).map toC) := by
  intro z hz
  obtain ⟨d,hd,_,hp⟩ := h.root hz
  exact primitive_norm (mem_Icc.mp hd).1 hp

theorem Range.size_F (h : Range n k) : Size (2^rank n k) (modulus n k) := by
  intro i
  have he := unit_height (h.monic.map toC) h.unit i
  rw [h.monic.natDegree_map,coeff_map,toC,Int.coe_castRingHom,Complex.norm_intCast] at he
  have hu := he.trans (pow_le_pow_right₀ (by norm_num) h.ranks)
  exact_mod_cast hu

theorem Range.coord_size (h : Range n k) (hj : j ≤ n) (i : ℕ) :
    |coord (modulus n k) j i| ≤ (capCol n k:ℤ) := by
  have he := coord_norm (h.monic.map toC) h.unit n j hj i
  rw [h.monic.natDegree_map,coord_map h.monic,toC,Int.coe_castRingHom,Complex.norm_intCast] at he
  have ht := he.trans (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α:=ℝ) n]) h.ranks)
  have hu : |coord (modulus n k) j i| ≤ ((1+2*n)^rank n k:ℕ) := by exact_mod_cast ht
  exact hu.trans (by exact_mod_cast F167.cap_dominates h.rank_pos n)

theorem Range.col_size (h : Range n k) (hj : j ≤ n) (r : Bool) (i : ℕ) :
    |column n k r j i| ≤ 2*(capCol n k:ℤ) := by
  rw [column,two_mul]
  refine (abs_add_le _ _).trans (add_le_add (h.coord_size hj _) ?_)
  split
  · rw [abs_mul,abs_neg_one_pow,one_mul]
    exact h.coord_size (by omega) _
  rw [abs_zero]
  positivity

theorem Range.coord_real (h : Range n k) (hj : j ≤ n) (i : ℕ) :
    |coord ((modulus n k).map toReal) j i| ≤ (capCol n k:ℝ) := by
  rw [coord_map h.monic,toReal,Int.coe_castRingHom]
  dsimp only
  exact_mod_cast h.coord_size hj i

theorem Range.real_bound (h : Range n k) (hc : c ≤ 1) (hr : RealImage n k c R) :
    Size (digitBound n k) (R %ₘ modulus n k) := by
  obtain ⟨W,hw,hb,he⟩ := hr
  intro i
  have hv : |((R %ₘ modulus n k).coeff i:ℝ)| ≤ n * (capCol n k:ℝ) := by
    change |toReal ((R %ₘ modulus n k).coeff i)| ≤ _
    rw [← coeff_map,← he,coeff_mod _ hw]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _
        ≤ ∑ _j ∈ range n, (capCol n k:ℝ) := by
          refine sum_le_sum fun j hj => ?_
          rw [abs_mul]
          exact (mul_le_of_le_one_left (abs_nonneg _) ((hb _ (mem_range.mp hj)).trans hc)).trans
            (h.coord_real (mem_range.mp hj).le i)
      _ = _ := by simp
  unfold digitBound
  exact_mod_cast hv

theorem Range.bits_bound (h : Range n k) :
    1000 * digitBound n k ≤ 2^F167.bits (rank n k) n := by
  have he := (F167.bits_spec (rank n k) n _).mp le_rfl
  unfold digitBound capCol
  rw [← mul_assoc]
  exact (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ h.rank_pos)).trans he

theorem Guards.bit_width (h : Guards n k) :
    (F167.bits (rank n k) n:ℝ) ≤ 2048*(16*k^2)*Real.log n := by
  have hh : 1 ≤ Real.log n := by linarith [h.large,level_half h.pos]
  refine (bit_upper h.rank_pos (h.rank_four.trans h.long) hh).trans ?_
  have hlog := h.log_pos
  gcongr
  exact_mod_cast h.rank_le

end
end XII
