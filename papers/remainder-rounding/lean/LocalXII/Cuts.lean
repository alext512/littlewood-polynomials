import LocalXII.Fringe

namespace LocalXII
open Polynomial Finset SignReserve
noncomputable section

variable {d n b : ℕ} {L G : ℤ[X]} {W : ℕ → ℝ} {H : ℕ → ℤ}

/-- The values on the original lifts are constrained only inside the word. -/
def AllOdd (n : ℕ) (H : ℕ → ℤ) := ∀ i < n, (2:ℤ) ∣ H i - 1
def Sym {R : Type} [Mul R] (n : ℕ) (σ : R) (f : ℕ → R) :=
  ∀ i < n, f (n-1-i) = σ * f i

structure GoodCut (G : ℤ[X]) (n : ℕ) (W : ℕ → ℝ) (b : ℕ) (x : Vec G) : Prop where
  odd : OddCut G b x
  close : Border G n b (x - pref G W b)

theorem odd_initial (G : ℤ[X]) (ok : AllOdd n H) (bn : b ≤ n) :
    OddCut G b (pref G (castZ H) b) := by
  let z (i : ℕ) := (H i - 1) / 2
  refine ⟨∑ i ∈ range b, z i • column G i, ?_⟩
  simp only [pref,castZ,center,← sum_sub_distrib,toR_sum,toR_smul,smul_sum]
  refine sum_congr rfl fun i hi => ?_
  have val : (2:ℝ) * (z i : ℝ) = H i - (1:ℝ) := by
    exact_mod_cast Int.mul_ediv_cancel' (ok i ((mem_range.mp hi).trans_le bn))
  change (H i:ℝ) • vec G i - vec G i = (2:ℝ) • ((z i:ℝ) • vec G i)
  rw [← mul_smul,val, sub_smul,one_smul]

theorem first_good (G : ℤ[X]) (size : G.natDegree ≤ n) (W : ℕ → ℝ) :
    GoodCut G n W 0 0 := by
  refine ⟨⟨0,by simp [center]⟩,?_⟩
  simpa only [pref,range_zero,sum_empty,sub_zero] using
    (zero_border size (Nat.zero_le n))

theorem last_good (size : G.natDegree ≤ n) (ok : AllOdd n H)
    (matchW : pref G W n = pref G (castZ H) n) :
    GoodCut G n W n (pref G W n) :=
  ⟨matchW.symm ▸ odd_initial G ok le_rfl,by rw [sub_self]; exact zero_border size le_rfl⟩

/-- Only the prefix at this cut enters the ordinary rounding. -/
def ordinaryCut (G : ℤ[X]) (b : ℕ) (p : Vec G) :=
  center G b + (2:ℝ) • toR (snapped G b ((1/2:ℝ) • (p-center G b)))

theorem ordinary_good (h : Signed L d) (g : GcdOf L d G) (le : G.natDegree ≤ b)
    (bn : b ≤ n) (w : ℕ → ℝ) :
    GoodCut G n w b (ordinaryCut G b (pref G w b)) := by
  let p := pref G w b
  let x := (1/2:ℝ) • (p-center G b)
  refine ⟨⟨snapped G b x, add_sub_cancel_left _ _⟩,?_⟩
  have eq : ordinaryCut G b p - p = (2:ℝ) • (toR (snapped G b x) - x) := by
    rw [smul_sub,show (2:ℝ) • x = p-center G b by unfold x; rw [smul_smul]; norm_num]
    change center G b + (2:ℝ) • toR (snapped G b x) - p = _
    abel
  change Border G n b (ordinaryCut G b p - p)
  rw [eq]
  exact (snapped_close h g le bn x).double

end
end LocalXII
