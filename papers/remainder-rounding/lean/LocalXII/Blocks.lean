import LocalXII.FixedEnd

namespace LocalXII
open Polynomial Finset SignReserve
noncomputable section

/-- No prescribed sign means that both reflections must be excluded. -/
def PairSpec (n : ℕ) (H : ℕ → ℤ) (W : ℕ → ℝ) : Option ℤ → Prop
  | none => True
  | some σ => Bit σ ∧ Even n ∧ Sym n σ H ∧ Sym n (σ:ℝ) W

def WordSpec (n : ℕ) (f : ℕ → ℤ) : Option ℤ → Prop
  | none => ¬Sym n 1 f ∧ ¬Sym n (-1) f
  | some σ => Sym n σ f

def blocks (L G : ℤ[X]) (d w n : ℕ) (t : Vec G) (P : ℕ → Vec G) :
    Option ℤ → ℕ → ℤ
  | none => free L G d w n P
  | some σ => folded L G d w (n/2) σ t P

variable {G L : ℤ[X]} {d n q w : ℕ} {δ : ℝ} {H f : ℕ → ℤ} {W : ℕ → ℝ} {mode : Option ℤ}

/-- Part D §3 on the corrected pair. No assumption on rationality, or on
how the data at the common factors were extended to G. -/
theorem blocks_correct (h : Signed L d) (g : GcdOf L d G) (s : Sizes d q w δ)
    (long : 4*w ≤ n) (odd : AllOdd n H) (align : pref G W n = pref G (castZ H) n)
    (cap : ∀ i < n, |W i| ≤ 1 - 3*δ/4) (par : PairSpec n H W mode) :
    let a := blocks L G d w n (pref G (castZ H) (n/2)) (pref G W) mode
    Rounded G n H W a (errorBound G w) ∧ WordSpec n a mode := by
  cases mode with
  | none => exact free_correct h g s long odd align cap
  | some σ =>
    obtain ⟨unit,⟨l,rfl⟩,a,b⟩ := par
    simp only [blocks,WordSpec,show (l+l)/2 = l by omega]
    exact folded_correct h g s long odd align cap unit a b

/-- Add the change of real representative only once, on the same row. -/
theorem Discrepancy.change {M T : ℝ} {U : ℕ → ℝ} (bal : Discrepancy G n U f M)
    (mass : ∑ i ∈ range n, |U i-W i| ≤ T) :
    Discrepancy G n W f (M+T) := by
  intro u cap i j le fit
  have sub : Ico i j ⊆ range n := fun _ h => mem_range.mpr ((mem_Ico.mp h).2.trans_le fit)
  have cut : |∑ k ∈ Ico i j, u (vec G k)*(U k-W k)| ≤ T := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun k => |U k-W k|) ?_).trans
      ((sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => abs_nonneg _)).trans mass))
    intro k hk
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (cap _ (mem_range.mp (sub hk)))
  convert (abs_add_le _ _).trans (add_le_add (bal u cap i j le fit) cut) using 2
  rw [← sum_add_distrib]
  exact sum_congr rfl fun k _ => by ring

theorem Discrepancy.increase {M N : ℝ} (bal : Discrepancy G n W f M) (le : M ≤ N) :
    Discrepancy G n W f N :=
  fun u cap i j ij jn => (bal u cap i j ij jn).trans le

end
end LocalXII
