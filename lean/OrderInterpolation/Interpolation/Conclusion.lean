import Interpolation.Combine
import Interpolation.Span
import Interpolation.Moments

namespace Interpolation
open Finset

open Polynomial

noncomputable section

namespace Plan

variable (S : Plan) {E : Finset ℕ} {H : ℤ[X]} {h i k : ℕ}

theorem internal (div : S.Q ∣ H) (hh : h ∈ S.m.divisors) (hi : i ≤ S.top) :
    phi (2^i*h)^S.a (2^i*h) ∣ H := by
  refine Dvd.dvd.trans ?_ div
  unfold Q
  refine Dvd.dvd.trans ?_ (dvd_prod_of_mem _ hh)
  exact dvd_prod_of_mem _ (mem_range.mpr (Nat.lt_succ_of_le hi))

theorem real_zero (div : S.Q ∣ H) {P : ℝ[X]} (deg : P.degree < (S.a 1 : WithBot ℕ)) :
    pair (fun j => P.eval (j:ℝ)) H = 0 := by
  have one : phi 1 ^ S.a 1 ∣ H := by
    simpa using S.internal div S.has_one (Nat.zero_le _)
  have out := internal_pair (by decide : 0 < 1) (show IsPrimitiveRoot (1:ℝ) 1 by simp)
    deg one
  rw [show weighted 1 P = fun j : ℕ => P.eval (j:ℝ) by funext j;simp [weighted]] at out
  exact out

/-- Each column is a polynomially weighted internal root with target
zero, or an external root with the explicit target from (19). -/
def Column (E : Finset ℕ) (f : ℕ → ℂ) (y : ℂ) : Prop :=
  (∃ h ∈ S.m.divisors, ∃ i ≤ S.top, ∃ (z : ℂ) (P : ℂ[X]),
    IsPrimitiveRoot z (2^i*h) ∧ P.degree < (S.a (2^i*h) : WithBot ℕ) ∧
    f = weighted z P ∧ y = 0) ∨
  (∃ p ∈ E, ∃ z : ℂ, IsPrimitiveRoot z (S.q p) ∧ f = (fun j => z^j) ∧
    y = (p:ℂ)^S.exponent p * ∑ j ∈ range (S.n % S.q p), z^j)

theorem column_value (ext : External E) (good : S.Good E H)
    {f y} (spec : S.Column E f y) : pair f H = y := by
  rcases spec with ⟨h,hh,i,hi,z,P,prim,deg,rfl,rfl⟩|⟨p,hp,z,prim,rfl,rfl⟩
  · have pos : 0 < 2^i*h := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pos_of_mem_divisors hh)
    exact internal_pair pos prim deg (S.internal good.2.1 hh hi)
  · have out := S.all_roots ext good p hp prim
    rw [eval₂_eq_sum] at out
    exact out

variable {ι : Type*} [Fintype ι] {F : ι → ℕ → ℂ} {Y : ι → ℂ}

def Test (F : ι → ℕ → ℂ) (Y : ι → ℂ) (w : ℕ → ℝ) :=
  ∀ i, ∑ j ∈ range S.n, (w j:ℂ) * F i j = Y i

theorem solve (ok : S.Fits) (ext : External E) (cols : ∀ i, S.Column E (F i) (Y i)) :
    ∃ H, S.Good E H ∧ (∀ i, pair (F i) H = Y i) ∧
      ∀ w, S.Test F Y w →
      ∀ (P : ℝ[X]) (g : ℕ → ℤ) (u : ℕ → ℝ),
      P.degree < (S.a 1 : WithBot ℕ) → (∀ j, u j = P.eval (j:ℝ) + g j) →
      Represented F u → Phase S.n w u g := by
  obtain ⟨H,good⟩ := S.interpolate ok ext
  have e : ∀ i, pair (F i) H = Y i := fun i => S.column_value ext good (cols i)
  refine ⟨H,good,e,?_⟩
  intro w test P g u deg extended span
  have matchesAll : Matches S.n w H u := from_span span fun i => (test i).trans (e i).symm
  exact phase good.1 matchesAll extended (S.real_zero good.2.1 deg)

end Plan
end

end Interpolation
