import LocalXII.Denominator
import LocalXII.Session

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Cost
open SignReserve Schedule Compression
open scoped Classical
variable {n d s j D u v q b : ℕ} {m g : ℕ → ℕ} {mode : Option ℤ}
  {L P G T : ℤ[X]} {A B W : ℝ[X]} {x y : ℝ}

structure Covers (q D n : ℕ) (mode : Option ℤ) (l : Book) : Prop where
  total : Scales q (rSum n D mode l)
  args : ∀ e ∈ l, Scales q e.A
  changes : ∀ e ∈ l, Scales q (e.diff D n)

theorem cover (hp : G.Monic) (hn : 2 ≤ n) (a : Scales q W) {l : Book}
    (r : Record n D mode m G T W g l) :
    Covers (q*totalDiv D n l) D n mode l := by
  induction r with
  | nil _ =>
    refine ⟨?_,by simp,by simp⟩
    intro i
    rw [rSum,coeff_zero]
    apply whole_zero
  | @next g s l U V step _ _ ih =>
    let e : Entry := ⟨s,g,gap mode (storedZ G T n D mode l) (storedR G W n D mode l),U,V⟩
    have old := (a.offset _).add (ih.total.rem hp)
    have scal : Scales (2*(q*totalDiv D n l)) e.A := old.gap mode _
    have corr := diff_scale (D:=D) e (mem_Icc.mp step.mem).1 hn scal
    have argument : Scales (q*totalDiv D n l*token D n e) e.A := by
      unfold token
      dsimp only
      rw [← mul_assoc,← mul_assoc (q * totalDiv D n l) 2,mul_comm (q * totalDiv D n l) 2]
      exact (scal.offset _).offset _
    change Covers (q*totalDiv D n (e::l)) D n mode (e::l)
    rw [totalDiv,← mul_assoc]
    refine ⟨(ih.total.offset _).add (corr.mix _ _),?_,?_⟩
    · intro t h
      rcases List.mem_cons.mp h with rfl|b
      · exact argument
      · exact (ih.args _ b).offset _
    · intro t h
      rcases List.mem_cons.mp h with rfl|b
      · exact corr
      · exact (ih.changes _ b).offset _

theorem data_scale (hp : G.Monic) (hn : 2 ≤ n) (a : Scales q W) {plan : Data}
    (r : Issued P G mode m g n D T W plan) :
    Covers (q*totalDiv D n plan.logs) D n mode plan.logs := by
  cases r
  exact cover hp hn a (by assumption)

end Cost

end
end LocalXII
