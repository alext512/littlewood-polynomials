import LocalXII.Cuts

namespace LocalXII
open Polynomial Finset SignReserve
noncomputable section

variable {d n b : ℕ} {L G : ℤ[X]} {W : ℕ → ℝ} {H : ℕ → ℤ}
    {σ : ℤ}

def turn (G : ℤ[X]) (n : ℕ) (σ : ℤ) := (σ:ℝ) • mirror G n

theorem turn_cast (G : ℤ[X]) (n : ℕ) (σ : ℤ) (x : Lat G) :
    turn G n σ (toR x) = toR (σ • mirrorZ G n x) := by
  simp only [turn,LinearMap.smul_apply,mirror,action_cast,toR_smul]

theorem turn_sq (h : Signed L d) (g : GcdOf L d G) (size : G.natDegree ≤ n)
    (unit : Bit σ) (x : Vec G) : turn G n σ (turn G n σ x) = x := by
  have sq : (σ:ℝ)*(σ:ℝ) = 1 := by exact_mod_cast unit.sq
  simp only [turn,LinearMap.smul_apply,map_smul,mirror_invol h g size,
    smul_smul,sq,one_smul]

theorem half_total (h : Signed L d) (g : GcdOf L d G) (size : G.natDegree ≤ n)
    (mid : b+b=n) (sym : Sym n (σ:ℝ) W) :
    pref G W b + turn G n σ (pref G W b) = pref G W n := by
  have eq := reflected_pref h g size W σ sym b (by omega)
  rw [show n-b=b by omega] at eq
  exact eq.symm

def middle (G : ℤ[X]) (b : ℕ) (σ : ℤ) (t p : Vec G) :=
  let c := toR (snapped G b ((1/4:ℝ) • (p-t)))
  t + (2:ℝ) • (c - turn G (b+b) σ c)

theorem middle_rule (h : Signed L d) (g : GcdOf L d G) (le : G.natDegree ≤ b)
    (unit : Bit σ) {t p : Vec G} (odd : OddCut G b t)
    (total : t + turn G (b+b) σ t = p + turn G (b+b) σ p) :
    let T := middle G b σ t p
    OddCut G b T ∧ Border G (b+b) b (T-p) ∧
      T + turn G (b+b) σ T = p + turn G (b+b) σ p := by
  let R := turn G (b+b) σ
  let y := (1/4:ℝ) • (p-t)
  let c := toR (snapped G b y)
  let e := (2:ℝ) • (c-y)
  have size : G.natDegree ≤ b+b := by omega
  have close : Fringe G (b+b) b e := snapped_close h g le (by omega) _
  have close' : Fringe G (b+b) b (R e) := Fringe.turn h g size rfl close
    (by exact_mod_cast unit.abs : |(σ:ℝ)| = 1)
  have sym : R p - R t = -(p-t) := by
    change t + R t = p + R p at total
    rw [show R p = t + R t - p by rw [total]; abel]
    abel
  have y' : R y = -y := by
    simp only [y,map_smul,map_sub,sym,smul_neg]
  have dy : (2:ℝ) • y + (2:ℝ) • y = p-t := by
    rw [← add_smul]
    unfold y
    rw [smul_smul]
    norm_num
  let T := t + (2:ℝ) • (c - R c)
  change OddCut G b T ∧ Border G (b+b) b (T-p) ∧ T + R T = p + R p
  refine ⟨?_,⟨_,_,close,close'.neg,?_⟩,?_⟩
  · have ev : Twice G ((2:ℝ) • (c - R c)) := by
      refine ⟨snapped G b y - σ • mirrorZ G (b+b) (snapped G b y),?_⟩
      rw [toR_sub,← turn_cast]
    unfold OddCut T
    rw [add_sub_right_comm]
    exact Twice.add odd ev
  · rw [show T-p = (2:ℝ) • (c - R c) - (p-t) by unfold T; abel,← dy]
    simp only [e,map_smul,map_sub,y',smul_sub,smul_neg]
    abel
  · change t + R t = p + R p at total
    have invol : R (R c) = c := turn_sq h g size unit _
    rw [← total]
    unfold T
    rw [map_add,map_smul,map_sub,invol,smul_sub,smul_sub]
    abel

end
end LocalXII
