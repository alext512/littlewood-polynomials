import XII.Fee

/-! Separate lower and upper neighbors, with an absolute Chebyshev bound. -/
namespace XII
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section
open scoped ArithmeticFunction

variable {n s t D : ℕ} {m : ℕ → ℕ} {A : ℝ}

structure Cheb (A : ℝ) : Prop where
  ge : 1 ≤ A
  bound : ∀ D : ℕ, mass (Icc 1 D) ≤ A * D

theorem cheb_exists : ∃ A : ℝ, Cheb A := by
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (mass_limit.eventually (gt_mem_nhds (show (1:ℝ) < 2 by norm_num)))
  have hp : 0 ≤ mass (range N) := sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
  refine ⟨4 + mass (range N),⟨by linarith,?_⟩⟩
  intro D
  rcases Nat.eq_zero_or_pos D with rfl|hd
  · simp [mass]
  have hs : Icc 1 D ⊆ range (D+1) := fun t ht => mem_range.mpr
    (Nat.lt_succ_of_le (mem_Icc.mp ht).2)
  have he : (1:ℝ) ≤ D := by exact_mod_cast hd
  refine (mass_mono hs).trans ?_
  by_cases hn : N ≤ D+1
  · have hh := hN (D+1) hn
    rw [div_lt_iff₀ (by positivity),Nat.cast_add,Nat.cast_one] at hh
    linarith [mul_nonneg hp (Nat.cast_nonneg (α:=ℝ) D)]
  have hh : range (D+1) ⊆ range N := range_mono (by omega)
  exact (mass_mono hh).trans (by linarith [mul_le_mul_of_nonneg_left he hp])

theorem Cheb.pos (h : Cheb A) : 0 < A := lt_of_lt_of_le zero_lt_one h.ge

theorem Cheb.interval (h : Cheb A) {S : Finset ℕ} {x : ℝ} (hx : 0 ≤ x)
    (hu : ∀ i ∈ S, 0 < i ∧ (i:ℝ) ≤ x) : mass S ≤ A*x := by
  have hs : S ⊆ Icc 1 ⌊x⌋₊ := fun i hi =>
    mem_Icc.mpr ⟨(hu i hi).1,Nat.le_floor (hu i hi).2⟩
  exact (mass_mono hs).trans ((h.bound _).trans
    (mul_le_mul_of_nonneg_left (Nat.floor_le hx) h.pos.le))

def upSum (m : ℕ → ℕ) (D s : ℕ) := ∑ x ∈ Icc 1 D, Λ x * (m (s*x):ℝ)
def lowSum (m : ℕ → ℕ) (D s : ℕ) := ∑ t ∈ Icc 1 D, lowerFee m s t

theorem upper_sum_le (m : ℕ → ℕ) (D : ℕ) (hs : 0 < s) :
    ∑ t ∈ Icc 1 D, upperFee m s t ≤ upSum m D s := by
  let T := (Icc 1 D).filter (fun t => s ∣ t)
  have hsub : T.image (·/s) ⊆ Icc 1 D := by
    intro x hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
    obtain ⟨ht,hd⟩ := mem_filter.mp ht
    obtain ⟨ht,hu⟩ := mem_Icc.mp ht
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd ht hd) hs,(Nat.div_le_self _ _).trans hu⟩
  have hi : Set.InjOn (·/s) (T : Set ℕ) := by
    intro i hi j hj he
    exact (Nat.mul_div_cancel' (mem_filter.mp hi).2).symm.trans
      ((congrArg (s*·) he).trans (Nat.mul_div_cancel' (mem_filter.mp hj).2))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (f:=fun x => Λ x * (m (s*x):ℝ)) hsub
    (fun _ _ _ => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)))
  rw [sum_image hi]
  have he : ∑ t ∈ T, upperFee m s t = ∑ t ∈ Icc 1 D, upperFee m s t := by
    apply sum_subset (filter_subset _ _)
    intro t ht hn
    have hu : ¬ s ∣ t := fun h => hn (mem_filter.mpr ⟨ht,h⟩)
    simp [upperFee,downCost,hu]
  rw [← he]
  exact le_of_eq (sum_congr rfl fun t ht => by
    have hd := (mem_filter.mp ht).2
    rw [upperFee,downCost,if_pos hd,Nat.mul_div_cancel' hd])

theorem bill_split (m : ℕ → ℕ) (D : ℕ) (hs : 0 < s) :
    bill m D s ≤ lowSum m D s + upSum m D s := by
  simp only [bill,fee,sum_add_distrib,lowSum]
  exact add_le_add le_rfl (upper_sum_le m D hs)

theorem lambda_pp (hd : IsPrimePow s) : Λ s = Real.log s.minFac :=
  by rw [ArithmeticFunction.vonMangoldt_apply,if_pos hd]

end
end XII
