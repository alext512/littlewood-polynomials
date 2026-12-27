import LocalXII.EndCaps
import LocalXII.Session
import Mathlib.RingTheory.AdjoinRoot

namespace LocalXII
open Polynomial Finset Arithmetic
noncomputable section

namespace Circuit
open Compression
open scoped Classical
variable {B : Type} [CommRing B] {ι κ τ α : Type} {s m D n j e a b R : ℕ}
open SignReserve Schedule Input
variable {K : Type} [CommRing K] [IsDomain K] {P Q : K[X]} {d : ℕ} {mode : Option ℤ}
theorem clipped (hp : P.Monic) (Q : K[X]) :
    pack P.natDegree (Q%ₘ P).coeff = Q%ₘ P := by
  ext i
  rw [Compression.site]
  split
  · rfl
  next hi =>
    rw [eq_comm]
    have lt := degree_modByMonic_lt Q hp
    exact coeff_eq_zero_of_degree_lt (lt.trans_le (degree_le_natDegree.trans (by exact_mod_cast not_lt.mp hi)))

def residueRear (hp : P.Monic) (n : ℕ) (Q : K[X]) :=
  AdjoinRoot.modByMonicHom hp (rear (AdjoinRoot.mk P) n P.natDegree (Q%ₘ P))

theorem fast_tail (hp : P.Monic) (h : P.natDegree ≤ n) (Q : K[X]) :
    tail P n Q = residueRear hp n Q := by
  rw [residueRear,← ev_rear _ h (clipped hp _),AdjoinRoot.modByMonicHom_mk]
  rfl

theorem fast_mix (ev : ℤ[X] →+* B) (h : d ≤ n) (V : ℤ[X]) (low : V.natDegree < d)
    (mode : Option ℤ) :
    ev (mix n V mode) =
      match mode with
      | none => ev V
      | some σ => ev V + ev (C σ)*rear ev n d V := by
  cases mode
  · rfl
  · rw [mix,Int.cast_id,_root_.map_add,_root_.map_mul,ev_rear ev h (pack_back low)]

theorem short_blank {L : ℤ[X]} (hp : L.Monic) (n : ℕ) (mode : Option ℤ) :
    blank n mode %ₘ L = AdjoinRoot.modByMonicHom hp (emptyRun (AdjoinRoot.mk L) n mode) := by
  rw [← ev_blank,AdjoinRoot.modByMonicHom_mk]

theorem short_entry {L : ℤ[X]} (hp : L.Monic) (h : d ≤ n) (V : ℤ[X]) (low : V.natDegree < d)
    (mode : Option ℤ) :
    baseAt n mode L V =
      AdjoinRoot.modByMonicHom hp
        (emptyRun (AdjoinRoot.mk L) n mode +
          (match mode with
           | none => AdjoinRoot.mk L V
           | some σ => AdjoinRoot.mk L V + AdjoinRoot.mk L (C σ)*rear (AdjoinRoot.mk L) n d V)) := by
  rw [← fast_mix _ h V low mode,← ev_blank,← _root_.map_add,AdjoinRoot.modByMonicHom_mk]
  rfl

end Circuit

end
end LocalXII
