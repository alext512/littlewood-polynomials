import LocalXII.TicketQ
import LocalXII.NoiseQ

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Cost
open SignReserve Schedule Compression
open scoped Classical
variable {n d s j D u v q b : ℕ} {m g : ℕ → ℕ} {mode : Option ℤ}
  {L P G T : ℤ[X]} {A B W : ℝ[X]} {x y : ℝ}
variable {U V J : ℤ[X]} {bad : Option ℂ} {e : Entry} {l : Book}
def draw (D : ℕ) := D+mapBits D D+1
def ink (D : ℕ) :=
  D+ticketBits D+draw D+Spec.digits D+mapBits D (D+D)+Spec.digits D+1

theorem aim_bound (hs : s ∈ Icc 1 D) (fit : A.natDegree ≤ D)
    (a : Height b A) (m : ℕ → ℕ) :
    Height (D+b+mapBits D D) (aim s D m A) := by
  have pos : 1 ≤ (fee m D s:ℝ) := by exact_mod_cast fee_pos (mem_Icc.mp hs).1 m D
  have k : |(2*(fee m D s:ℝ))⁻¹| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith)
  have size := (natDegree_hasseDeriv_le A (m s)).trans ((Nat.sub_le _ _).trans fit)
  have h := ((a.hasse fit (m s)).lin k).rem (cycle hs) ((natDegree_C_mul_le _ _).trans size)
  rwa [map_cyclotomic] at h

theorem draw_bound (hs : s ∈ Icc 1 D) (fit : A.natDegree ≤ D)
    (a : Height b A) (p : Rounding s D m A bad U V) :
    Bits (b+draw D) U := by
  have e : Height (D+b+mapBits D D) (U.map toReal - aim s D m A) :=
    fun i => ((p.close i).trans (radius_pos bad).2).trans (one_le_pow₀ (by norm_num))
  have g := e.add (aim_bound hs fit a m)
  rwa [sub_add_cancel,show D+b+mapBits D D+1 = b+draw D by unfold draw; omega] at g

theorem ink_bound (hs : s ∈ Icc 1 D) (fit : A.natDegree ≤ D)
    (rank : (layers D (before g s)).natDegree ≤ D)
    (a : Height b A) (p : Rounding s D (before g s) A bad U V) :
    Bits (b+ink D) (changeZ s D g U V) := by
  have up := (Nat.totient_le s).trans (mem_Icc.mp hs).2
  have deg : V.natDegree ≤ D := p.inverse.1.le.trans up
  have mat := (ticket_bound hs rank p.inverse).mul (draw_bound hs fit a p) deg
  have adj := mat.rem (cycle hs) (natDegree_mul_le.trans
    (Nat.add_le_add deg (p.degree.le.trans up)))
  have out := ((products _ rank).bits.mul adj rank).twice
  exact out.mono (by unfold ink; omega)

end Cost

end
end LocalXII
