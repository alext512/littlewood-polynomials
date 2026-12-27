import LocalXII.EquationsD
import LocalXII.Stage

namespace LocalXII
open Polynomial Finset SignReserve
noncomputable section

namespace Input
variable {n d : ℕ} {mode : Option ℤ} {σ : ℤ} {P Q H K : ℤ[X]} {W : ℝ[X]}

/-- Only binary unknowns are needed. An implementation may eliminate the system
after dividing the even right hand side by two, then divide the residual by four. -/
structure Decision (P T : ℤ[X]) (n : ℕ) (mode : Option ℤ) (V U : ℤ[X]) : Prop where
  digits : Binary P V
  checks : System P T V n mode
  quotient : debt P T n mode V = 4*U

theorem solvable (hn : 0 < n) (fr : Frame n mode H W)
    (hp : P.Monic) (recip : P ∣ P.reverse) :
    ∃ V U, Decision P (H%ₘ P) n mode V U := by
  obtain ⟨V,hV⟩ := exists_binary hn fr hp recip
  obtain ⟨U,eq⟩ := hV.2
  exact ⟨V,U,hV.1,(solve_iff hp _ _ _ hV.1).mp hV,eq⟩

def Procedure := ℤ[X] → ℤ[X] → ℕ → Option ℤ → ℤ[X] × ℤ[X]

def ValidProcedure (f : Procedure) :=
  ∀ P T n mode, (∃ V U, Decision P T n mode V U) →
    Decision P T n mode (f P T n mode).1 (f P T n mode).2

theorem possible : ∃ f, ValidProcedure f := by
  classical
  have one (P T : ℤ[X]) (n : ℕ) (mode : Option ℤ) :
      ∃ x : ℤ[X] × ℤ[X], (∃ V U, Decision P T n mode V U) →
        Decision P T n mode x.1 x.2 := by
    by_cases h : ∃ V U, Decision P T n mode V U
    · obtain ⟨V,U,e⟩ := h
      exact ⟨(V,U),fun _ => e⟩
    exact ⟨(0,0),fun e => False.elim (h e)⟩
  choose f spec using one
  exact ⟨f,spec⟩

def earlySlots (f : Procedure) (P T : ℤ[X]) (n : ℕ) (mode : Option ℤ) :=
  complete mode (f P T n mode).1 (f P T n mode).2

theorem chosen {f : Procedure} (vf : ValidProcedure f) (hn : 0 < n)
    (fr : Frame n mode H W) (hp : P.Monic) (recip : P ∣ P.reverse)
    (sz : P.natDegree < n) (ag : Agree P H W) :
    let Q := earlySlots f P (H%ₘ P) n mode
    let B := lifted n mode Q
    Short P Q ∧ Frame n mode B W ∧ P ∣ B - H ∧ Agree P B W := by
  have d := vf _ _ _ _ (solvable hn fr hp recip)
  obtain ⟨ss,frame,dv⟩ := system_correct hn fr hp recip sz d.digits d.quotient
  refine ⟨ss,frame,dv,?_⟩
  have c := Polynomial.map_dvd Arithmetic.toReal dv
  rw [Polynomial.map_sub] at c
  unfold Agree
  convert dvd_sub ag c using 1
  abel

end Input

end
end LocalXII
