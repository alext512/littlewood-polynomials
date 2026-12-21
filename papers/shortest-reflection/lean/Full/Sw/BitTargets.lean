import Sw.LemmaFour

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Symmetry
namespace Criteria
namespace Coins
open Biased Real
variable {n m k Q : ℕ} {u w : Bias n} {x y : Fin n → ℤ}
  {V : Table n k} {a : Mode k Q}

def bit (b : Bool) : ℤ := if b then 1 else 0
def prob (w : ℝ) := (1+w)/2
def target (x : Fin n → ℤ) (i : Fin n) : ℤ := (1+x i)/2
def out (V : Table n k) (s : Sample n) := reading V (fun i => bit (s i))
def mass (V : Table n k) (w : Bias n) (x : Fin n → ℤ) :=
  ∑ s : Sample n, if out V s = reading V x then Biased.weight w s else 0
def matchMean (V : Table n k) (w : Bias n) (x : Fin n → ℤ) : Prop :=
  ∀ j, (reading V x j:ℝ) = ∑ i, prob (w i)*(V i j:ℝ)

theorem signs_eq (b : Bool) : 2*bit b = 1+sign b := by cases b <;> decide

theorem two_target (z : OddAt x) (i : Fin n) : 2*target x i = 1+x i := by
  have := z i
  unfold target
  omega

theorem target_mean (eq : Agrees V w x) (z : OddAt x) : matchMean V w (target x) := by
  intro j
  apply mul_left_cancel₀ (show (2:ℝ) ≠ 0 by norm_num)
  have l : 2*reading V (target x) j = (∑ i, V i j) + reading V x j := by
    simp only [reading,mul_sum,←mul_assoc,two_target z,add_mul,one_mul,sum_add_distrib]
  have h : 2*(reading V (target x) j:ℝ) = (∑ i, (V i j:ℝ))+(reading V x j:ℝ) := by
    exact_mod_cast l
  rw [h,←eq,←sum_add_distrib,mul_sum]
  exact sum_congr rfl fun _ _ => by unfold prob; ring

theorem output_iff (z : OddAt x) (s : Sample n) :
    out V s = reading V (target x) ↔ output V s = reading V x := by
  have l (j : Fin k) : 2*out V s j = (∑ i, V i j) + output V s j := by
    simp only [out,reading,mul_sum,←mul_assoc,signs_eq,add_mul,one_mul,sum_add_distrib,output]
  have r (j : Fin k) : 2*reading V (target x) j = (∑ i, V i j) + reading V x j := by
    simp only [reading,mul_sum,←mul_assoc,two_target z,add_mul,one_mul,sum_add_distrib]
  constructor <;> intro e <;> funext j <;> have := congrFun e j <;> have := l j <;> have := r j <;> omega

theorem difference (V : Table n k) (s : Sample n) (x : Fin n → ℤ) :
    out V s - reading V x = reading V (fun i => bit (s i) - x i) := by
  funext j
  simp only [Pi.sub_apply,out,reading,sub_mul,sum_sub_distrib]

theorem within (bd : Biased.bounded w) (eq : matchMean V w x)
    (b : Biased.budget V Q) (s : Sample n) (j : Fin k) :
    |(out V s - reading V x) j| < (Q:ℤ) := by
  have g : |((out V s j:ℝ) - (reading V x j:ℝ))| ≤ ∑ i, |(V i j:ℝ)| := by
    rw [eq,out,reading,Int.cast_sum,←sum_sub_distrib]
    apply (abs_sum_le_sum_abs ..).trans
    apply sum_le_sum
    intro i _
    rw [Int.cast_mul,←sub_mul,abs_mul]
    apply mul_le_of_le_one_left (abs_nonneg _)
    obtain ⟨l,h⟩ := abs_le.mp (bd i)
    cases e : s i <;> simp [bit,prob,abs_le] <;> constructor <;> linarith
  rw [Pi.sub_apply]
  exact lt_of_le_of_lt (by exact_mod_cast g) (b j)

end Coins
end Criteria

end
end Shortest.Frequency
