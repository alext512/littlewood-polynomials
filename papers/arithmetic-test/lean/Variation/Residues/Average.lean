import Residues.Sequence
import Residues.Slots

open Finset
namespace Residues
noncomputable section

variable {K : Type*} [Field K]

/-- Spread a single input over its m forward translates. -/
def scatter (J m : ℕ) (i : ℤ) (x : K) : Seq K :=
  ∑ d ∈ range m, Finsupp.single (site J i d) (x / (m:K))

def average (J m : ℕ) (u : Seq K) : Seq K := u.sum (scatter J m)

def pull (J m : ℕ) (f : ℤ → K) (i : ℤ) :=
  (∑ d ∈ range m, f (site J i d)) / (m:K)

theorem score_scatter (J m : ℕ) (i : ℤ) (x : K) (f : ℤ → K) :
    score (scatter J m i x) f = x * pull J m f i := by
  unfold score scatter
  rw [← Finsupp.sum_finset_sum_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
  change (∑ d ∈ range m, score (Finsupp.single (site J i d) (x/(m:K))) f) = _
  simp only [score_single,pull,← mul_sum]
  ring

theorem duality (J m : ℕ) (u : Seq K) (f : ℤ → K) :
    score (average J m u) f = score u (pull J m f) := by
  unfold score average
  rw [Finsupp.sum_sum_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
  change u.sum (fun i y => score (scatter J m i y) f) = _
  simp only [score_scatter]

theorem select_site (J d : ℕ) (i j : ℤ) :
    select (K := K) j (site J i d) = select (j-↑(d*J)) i := by
  simp only [select,site]
  split <;> split <;> first | rfl | omega

/-- The actual coordinate formula in the paper, with no truncation. -/
theorem average_value (J m : ℕ) (u : Seq K) (j : ℤ) :
    average J m u j = (∑ d ∈ range m, u (j-(d:ℤ)*J)) / (m:K) := by
  rw [← score_select,duality]
  unfold pull
  simp only [select_site,div_eq_mul_inv]
  rw [score_scale,score_sum u (range m) (fun d => select (j-↑(d*J)))]
  simp only [score_select,Nat.cast_mul]

theorem pull_commute (J m n : ℕ) (f : ℤ → K) :
    pull J m (pull J n f) = pull J n (pull J m f) := by
  funext i
  simp only [pull,div_eq_mul_inv,← sum_mul]
  rw [sum_comm]
  have e : ∀ a b, site J (site J i a) b = site J (site J i b) a :=
    fun _ _ => add_right_comm _ _ _
  conv_lhs =>
    enter [1,1,2,b,2,a]
    rw [e]
  ring

end
end Residues
