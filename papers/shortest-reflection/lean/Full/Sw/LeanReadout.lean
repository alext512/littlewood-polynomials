import Sw.LeanSigned

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Refinement
open Sieve
set_option exponentiation.threshold 6000000

variable {v : Tag} {p i j d k n r a b c m t β W M D R : ℕ} {s : Frame}
variable {F A S Z : ℤ[X]} {w : Symmetry.Seq ℝ}

open Symmetry Grid31 Reflection
variable {E : Finset ℕ} {u z : Word} {h l ρ : ℕ}

open Criteria
variable {σ : ℤ}

theorem double_read {V : Biased.Table (m+m) d} {b : Biased.Bias (m+m)}
    {x : Fin (m+m) → ℤ} {y : Fin m → ℤ}
    (sg : σ=1 ∨ σ= -1) (p : ∀ i : Fin (m+m), b i.rev = σ*b i)
    (t : ∀ i : Fin (m+m), x i.rev = σ*x i)
    (e : Reached (halfV σ V) (front b) (front x) y) :
    Reached V b x (doubled σ y) := by
  have g : doubled σ (front x) = x := by
    funext j
    refine halves (P:=fun i => doubled σ (front x) i = x i) ?_ ?_ j
    · intro i; rw [doubled_left]; rfl
    intro i; rw [doubled_right,rightOf,t];rfl
  have h : avg σ b = front b := by
    funext i
    rw [avg,rightOf,p,front]
    rcases sg with rfl|rfl <;> push_cast <;> ring
  refine ⟨?_,?_,?_⟩
  · apply halves
    · intro j; rw [doubled_left]; exact e.sign j
    intro j
    rw [doubled_right]
    rcases sg with rfl|rfl <;> rcases e.sign j with a|a <;> simp [a]
  · intro j; rw [reading_half,e.total,←reading_half,g]
  rw [←h] at e
  exact e.forced_pair sg (fun i _ => p i)

theorem AlignedSites.solution {y : Fin n → ℤ} (j : AlignedSites n r S E u A w)
    (z : ∀ i ∈ E, u i=1 ∨ u i= -1)
    (d : Reached (joint n (r+1) 923521) (traceAt w n) (valuesOf A n) y) :
    Signs n (extendFin y) ∧ Exact n r (extendFin y) ∧
      X^923521-1 ∣ S - poly n (extendFin y) ∧ Follows E u (extendFin y) := by
  obtain ⟨s,e,c,f⟩ := d.realizes (s:=frame31) j.len
  refine ⟨s,?_,?_,?_⟩
  · rw [exact_iff]
    refine ⟨?_,fun h => j.sharp ?_⟩
    · simpa only [sub_add_cancel] using dvd_add ((pow_dvd_pow _ (Nat.le_succ r)).trans e) j.zeros
    simpa only [sub_sub_cancel] using dvd_sub h e
  · convert dvd_sub j.classes c using 1
    ring
  intro i hi
  have g := f i (mem_range.mp (j.interior.sub hi)) (by rw [j.sites _ hi,real_sign z hi])
  exact_mod_cast g.trans (j.sites i hi)

end Refinement

end
end Shortest.Frequency
