import Block14.Model

open Finset
namespace Block14

def inner (f z : Word) : ℤ := ∑ i ∈ range 31, f i * z i

/-- An integral combination of the fourteen binomial rows. -/
def dual (v : ℕ → ℕ) (i : ℕ) :=
  tot (fun b => ((v b : ℤ) * bin i b)) 14

def pair (w : ℕ) (σ : ℤ) (f : Word) : Word :=
  fun i => f i + σ * f (mate w i)

def Aligned (w : ℕ) (σ : ℤ) (z : Word) :=
  σ = 0 ∨ Reflects w σ z

variable {w C : ℕ} {σ : ℤ} {z : Word}

theorem dual_zero (h : Modular w C z) (v : ℕ → ℕ) :
    (31:ℤ) ∣ inner (dual v) z := by
  simp only [inner,dual,tot_eq,bin_eq,sum_mul,mul_assoc]
  rw [sum_comm]
  apply dvd_sum
  intro b hb
  rw [← mul_sum]
  exact dvd_mul_of_dvd_right (h.2 b (mem_range.mp hb)) _

theorem pair_inner (hw : w ≤ 31) (s : Aligned w σ z) (f : Word) :
    inner (pair w σ f) z = (if σ = 0 then 1 else 2) * inner f z := by
  by_cases zero : σ = 0
  · simp [inner,pair,zero]
  have refl := s.resolve_left zero
  have swap : (∑ i ∈ range 31, σ*f (mate w i)*z i) = inner f z := by
    refine sum_bij' (fun i _ => mate w i) (fun i _ => mate w i)
      (fun i _ => mem_range.mpr (mate_lt w i))
      (fun i _ => mem_range.mpr (mate_lt w i))
      (fun _ hi => mate_twice hw (mem_range.mp hi))
      (fun _ hi => mate_twice hw (mem_range.mp hi)) ?_
    intro i hi
    rw [refl i (mem_range.mp hi)]
    ring
  rw [if_neg zero, two_mul]
  simp only [inner,pair,add_mul,sum_add_distrib] at swap ⊢
  rw [swap]

theorem rows_equal {f g : Word} (h : ∀ i < 31, f i ≡ g i [ZMOD 31]) :
    inner f z ≡ inner g z [ZMOD 31] := by
  rw [Int.modEq_iff_dvd,inner,inner,← sum_sub_distrib]
  apply dvd_sum
  intro i hi
  rw [← Int.modEq_iff_dvd]
  exact (h i (mem_range.mp hi)).mul_right _

theorem linear_test (hw : w ≤ 31) (m : Modular w C z) (s : Aligned w σ z)
    (v : ℕ → ℕ) (f : Word)
    (h : ∀ i < 31, pair w σ (dual v) i ≡ pair w σ f i [ZMOD 31]) :
    (31 : ℤ) ∣ inner f z := by
  have e := rows_equal (z := z) h
  rw [pair_inner hw s,pair_inner hw s] at e
  have p := Int.modEq_iff_dvd.mp e
  have zero := dual_zero m v
  split at p <;> omega

end Block14
