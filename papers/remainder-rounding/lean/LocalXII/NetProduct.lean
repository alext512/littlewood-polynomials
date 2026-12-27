import LocalXII.NetRatio

namespace LocalXII
open Polynomial Finset
noncomputable section

namespace Sampling
open scoped Classical
variable {d n r m k j i u q b t a h v : ℕ} {p : ℂ[X]} {x y : ℝ}

theorem slope_pos (j : ℕ) {k : ℕ} (hk : 1 ≤ k) : 0 < slope j k := by
  unfold slope
  positivity

theorem upper_slope (j m : ℕ) :
    ∏ k ∈ Icc 1 m, slope j k ≤ ∏ k ∈ Icc 1 (m-j), slope j k := by
  have sub : Icc 1 (m-j) ⊆ Icc 1 m :=
    fun _ h => mem_Icc.mpr ⟨(mem_Icc.mp h).1,(mem_Icc.mp h).2.trans (Nat.sub_le _ _)⟩
  have nonneg : 0 ≤ ∏ k ∈ Icc 1 (m-j), slope j k :=
    prod_nonneg fun _ h => (slope_pos _ (mem_Icc.mp h).1).le
  have le : ∏ k ∈ Icc 1 m \ Icc 1 (m-j), slope j k ≤ 1 := by
    refine prod_le_one (fun _ h => (slope_pos _ (mem_Icc.mp (mem_sdiff.mp h).1).1).le) ?_
    intro k hk
    have := (mem_Icc.mp (mem_sdiff.mp hk).1).1
    unfold slope
    exact (div_le_one (by positivity)).mpr (by simp)
  have f := mul_le_mul_of_nonneg_right le nonneg
  rw [prod_sdiff sub,one_mul] at f
  exact f

theorem slope_price (mem : j ∈ Icc 1 m) :
    (∏ k ∈ (Icc 1 m).erase j, ratio j k * slope j k) ≤ 2 := by
  have hj := (mem_Icc.mp mem).1
  have hj' : (0:ℝ) < j := by exact_mod_cast (show 0 < j from hj)
  have erase : (Icc 1 m).erase j = Icc 1 (j-1) ∪ Icc (j+1) m := by
    ext k
    simp only [mem_erase,mem_Icc,mem_union] at *
    omega
  have dis : Disjoint (Icc 1 (j-1)) (Icc (j+1) m) := by
    rw [disjoint_left]
    intro k h1 h2
    have := mem_Icc.mp h1
    have := mem_Icc.mp h2
    omega
  have A : (∏ k ∈ (Icc 1 m).erase j, ratio j k) =
      (∏ k ∈ Icc 1 (m-j), slope j k)⁻¹ := by
    rw [erase,prod_union dis,left,right,one_mul,prod_inv_distrib]
  have B : (∏ k ∈ (Icc 1 m).erase j, slope j k) = 2 * ∏ k ∈ Icc 1 m, slope j k := by
    have eq : slope j j = 1/2 := by unfold slope; field_simp; ring
    rw [← mul_prod_erase _ _ mem,eq,← mul_assoc]
    norm_num
  have p := prod_pos (f:=slope j) (s:=Icc 1 (m-j)) fun k hk => slope_pos _ (mem_Icc.mp hk).1
  rw [prod_mul_distrib,A,B,inv_mul_le_iff₀ p,mul_comm _ (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (upper_slope _ _) (by norm_num)

end Sampling

end
end LocalXII
