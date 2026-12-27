import LocalXII.NetCoordinates
import SignReserve.Gather

namespace LocalXII
open Polynomial Finset
noncomputable section

namespace Sampling
open scoped Classical
variable {d n r m k j i u q b t a h v : ℕ} {p : ℂ[X]} {x y : ℝ}
open SignReserve
variable {L G : ℤ[X]} {w : ℕ}
variable {v : ZV G.natDegree}
variable {V : ℕ → ZV r}
def total {R E : Type} [Ring R] [AddCommGroup E] [Module R E]
    (V : ℕ → E) (q u w : ℕ) (f : ℕ → R) := ∑ i ∈ range w, f i • V (i*q^u)

theorem reduce {R E : Type} [Ring R] [AddCommGroup E] [Module R E]
    (V : ℕ → E) (c f : ℕ → R) :
    total V q u w (fun i => c i - f i) = total V q u w c - total V q u w f := by
  simp only [total,sub_smul,sum_sub_distrib]

theorem spread_at {R E : Type} [Ring R] [AddCommGroup E] [Module R E]
    (V : ℕ → E) (z : Fin r → R) (p : Fin r → ℕ) (hp : ∀ i, p i < w) :
    total V q u w (gather p z) = ∑ i, z i • V (p i*q^u) :=
  gather_sum p z (fun i => V (i*q^u)) hp

theorem spread_cost (p : Fin r → ℕ) (c : RV r) (j : ℕ) :
    |gather p c j| ≤ ∑ i, |c i| := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i _
  split <;> simp [abs_nonneg]

theorem sparse_cost {v : ZV r} (t : Point V q u v) (p : Fin r → ℕ) (j : ℕ) :
    |gather p t.e j| ≤ (r:ℝ)/2 := by
  refine (spread_cost p _ _).trans ((sum_le_sum (g:=fun _ => (1:ℝ)/2) (fun i _ =>
    t.tight i)).trans ?_)
  simp
  exact le_of_eq (by ring)

end Sampling

end
end LocalXII
