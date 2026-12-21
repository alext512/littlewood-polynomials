import Sw.PoleShift

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Poles
open Symmetry Spectrum

variable {L n k q d e p i j b t G D h : ℕ} {u v a : Seq ℂ}
  {m μ : ℕ → ℕ} {s : Finset ℕ} {z w : ℂ} {P Q : ℂ[X]} {A B F T : ℤ[X]} {H : ℝ}


variable {c r : Family}

def across (s : Finset ℕ) (μ : ℕ → ℕ) (c : Family) (x : ℤ) : Seq ℂ :=
  ∑ e ∈ s, ∑ z ∈ primitiveRoots e ℂ, ∑ i ∈ range (μ e),
    (c e z i*z^x) • negativeWave x z i

theorem across_all (s : Finset ℕ) (μ : ℕ → ℕ) (c : Family) :
    across s μ c 0 = expansion s μ c := by
  have f (z : ℂ) (i : ℕ) : negativeWave 0 z i = wave z i := by
    funext j
    simp [negativeWave,wave]
  simp only [across,expansion,zpow_zero,mul_one,f]

theorem across_next (pos : ∀ i ∈ s, 0 < i)
    (μ : ℕ → ℕ) (c : Family) (x : ℤ) :
    act (X:ℤ[X]) (across s μ c x) = across s μ c (x+1) := by
  funext j
  rw [←pow_one (X:ℤ[X]),act_Xpow]
  simp only [across,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,negativeWave,
    Int.cast_add,Int.cast_one,Nat.cast_add,Nat.cast_one]
  refine sum_congr rfl fun e he => sum_congr rfl fun z hz => sum_congr rfl fun i _ => ?_
  have zn := ((mem_primitiveRoots (pos _ he)).mp hz).ne_zero (pos _ he).ne'
  rw [zpow_add₀ zn,zpow_one,pow_succ,←add_assoc,add_right_comm (x:ℂ) (j:ℂ) 1]
  ring

theorem across_kills (pos : ∀ i ∈ s, 0 < i)
    (μ : ℕ → ℕ) (c : Family) (x : ℤ) :
    act (fieldP s μ) (across s μ c x) = 0 := by
  simp only [across,act_sumSeq]
  refine sum_eq_zero fun e he => sum_eq_zero fun z hz => sum_eq_zero fun i hi => ?_
  rw [←agrees,map_smul,agrees,negative_killed x he (pos _ he)
    ((mem_primitiveRoots (pos _ he)).mp hz) (mem_range.mp hi),smul_zero]

end Poles

end
end Shortest.Frequency
