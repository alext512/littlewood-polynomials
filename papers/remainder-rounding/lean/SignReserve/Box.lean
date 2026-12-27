import SignReserve.Average

namespace SignReserve
open Finset Polynomial
noncomputable section

/-- Symmetric box image on precisely the named sites. -/
def Box {r : ℕ} (V : ℕ → ZV r) (S : Finset ℕ) (u : ℝ) (x : RV r) : Prop :=
  ∃ f : ℕ → ℝ, (∀ i ∈ S, |f i| ≤ u) ∧ ∑ i ∈ S, f i • realCol V i = x

variable {r n d : ℕ} {S T D : Finset ℕ} {V : ℕ → ZV r} {x y : RV r} {u t : ℝ}

theorem Box.weaken (h : Box V S u x) (le : u ≤ t) : Box V S t x := by
  obtain ⟨f,cap,eq⟩ := h
  exact ⟨f,fun i hi => (cap i hi).trans le,eq⟩

theorem Box.add (h : Box V S u x) (k : Box V S t y) : Box V S (u+t) (x+y) := by
  obtain ⟨f,cap,eq⟩ := h
  obtain ⟨g,bnd,rep⟩ := k
  exact ⟨fun i => f i + g i,fun i hi => (abs_add_le ..).trans (add_le_add (cap i hi) (bnd i hi)),
    by simp only [add_smul,sum_add_distrib,eq,rep]⟩

variable {L G : ℤ[X]}

theorem rate_nonneg (d n : ℕ) : 0 ≤ rate d n := by unfold rate; positivity

theorem transfer (h : Signed L d) (g : GcdOf L d G) (sub : D ⊆ range n)
    (size : 16*d^2*(D.card+1) ≤ n) (c : ℕ → ℝ) (cost : ∑ i ∈ D, |c i| ≤ t) :
    Box (column G) (range n \ D) (rate d n*t) (∑ i ∈ D, c i • realCol (column G) i) := by
  choose! a cap repr using fun j (hj : j ∈ D) => single_mean h g (mem_range.mp (sub hj)) size
  refine ⟨fun i => ∑ j ∈ D, c j * a j i,fun i _ => ?_,?_⟩
  · apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ j ∈ D, rate d n * |c j| := by
        apply sum_le_sum
        intro j hj
        rw [abs_mul,mul_comm]
        exact mul_le_mul_of_nonneg_right (cap j hj i) (abs_nonneg _)
      _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left cost (rate_nonneg _ _)
  · simp only [Finset.sum_smul,mul_smul]
    rw [sum_comm]
    simp only [← Finset.smul_sum]
    exact sum_congr rfl fun j hj => by rw [repr j hj]

/-- A prescription changes the charge by at most one per specified site. -/
theorem charges {p : ℕ → ℤ} {f : ℕ → ℝ} (dis : Disjoint S T)
    (bits : ∀ i ∈ T, Bit (p i)) (cap : ∀ i ∈ S ∪ T, |f i| ≤ 1) (V : ℕ → ZV r) :
    ∃ c : ℕ → ℝ, (∑ i ∈ S ∪ T, |c i|) ≤ S.card + 2*(T.card:ℝ) ∧
      ∑ i ∈ S ∪ T, c i • realCol V i =
        (∑ i ∈ S ∪ T, f i • realCol V i) - toR (∑ i ∈ T, p i • V i) := by
  let c (i : ℕ) := if i ∈ T then f i - (p i:ℝ) else f i
  have left (i) (hi : i ∈ S) : c i = f i :=
    if_neg (fun x => disjoint_left.mp dis hi x)
  have right (i) (hi : i ∈ T) : c i = f i - (p i:ℝ) := if_pos hi
  refine ⟨c,?_,?_⟩
  · rw [sum_union dis]
    have a : ∑ i ∈ S, |c i| ≤ ∑ _ ∈ S, (1:ℝ) := by
      apply sum_le_sum
      intro i hi
      rw [left i hi]
      exact cap i (mem_union_left _ hi)
    have b : ∑ i ∈ T, |c i| ≤ ∑ _ ∈ T, (2:ℝ) := by
      apply sum_le_sum
      intro i hi
      rw [right i hi]
      have hp : |(p i:ℝ)| = 1 := by exact_mod_cast (bits i hi).abs
      exact (abs_sub _ _).trans (by rw [hp]; linarith [cap i (mem_union_right _ hi)])
    simpa only [sum_const,nsmul_eq_mul,mul_one,mul_comm (T.card:ℝ)] using add_le_add a b
  · rw [sum_union dis,sum_union dis,add_sub_assoc]
    simp only [toR_sum,toR_smul,← sum_sub_distrib]
    apply congrArg₂ (· + ·)
    · exact sum_congr rfl fun i hi => by rw [left i hi]
    · exact sum_congr rfl fun i hi => by rw [right i hi,sub_smul]; rfl

end
end SignReserve
