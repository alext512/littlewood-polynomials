import LocalXII.RunningQ

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Cost
open SignReserve Schedule Compression
open scoped Classical
variable {n d s j D u v q b : ℕ} {m g : ℕ → ℕ} {mode : Option ℤ}
  {L P G T : ℤ[X]} {A B W : ℝ[X]} {x y : ℝ}
variable {U V J : ℤ[X]} {bad : Option ℂ} {e : Entry} {l : Book}
theorem all_bound (hp : Circle D G) (hz : Bits b T) (hr : Height b W)
    (val : ∀ σ, mode = some σ → Bit σ) (hd : 1 ≤ D)
    (long : 100*D^7 ≤ n) (fit : (layers D g).natDegree ≤ D)
    (sm : LeanBook D l) (r : Record n D mode m G T W g l) :
    Expenses (b+l.length*slope D n) D n mode l := by
  induction r with
  | nil _ =>
    have hn : 0 < n := by have := (long_enough hd long).1; omega
    refine ⟨?_,?_,?_,?_,by simp⟩
    · simp only [zSum,Bits,Polynomial.map_zero]; exact hzero _
    · exact hzero _
    · simpa only [zSum,natDegree_zero] using hn
    · simpa only [rSum,natDegree_zero] using hn
  | @next g s l U V step _ tick ih =>
    have low := step.shrink.le.trans fit
    have old := ih low ⟨(Nat.le_succ _).trans sm.1,fun t h =>
      sm.2 t (List.mem_cons_of_mem _ h)⟩
    have le := Nat.le_add_right b (l.length*slope D n)
    rw [List.length_cons,Nat.succ_mul,← add_assoc]
    exact next_bound hp (hz.mono le) (hr.mono le) old val long low
      (sm.2 _ (List.mem_cons_self ..)) tick

theorem final_bound (hp : Circle D G) (hz : Bits b T) (hr : Height b W)
    (val : ∀ σ, mode = some σ → Bit σ) (hd : 1 ≤ D)
    (long : 100*D^7 ≤ n) (fit : (layers D g).natDegree ≤ D)
    (sm : LeanBook D l) (r : Record n D mode m G T W g l) :
    Expenses (b+D*slope D n) D n mode l :=
  (all_bound hp hz hr val hd long fit sm r).mono
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ sm.1) _)

end Cost

end
end LocalXII
