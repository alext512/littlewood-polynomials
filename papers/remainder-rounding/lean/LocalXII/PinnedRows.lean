import LocalXII.Trim
import LocalXII.EncodedQ

namespace LocalXII
open Polynomial Finset Arithmetic
noncomputable section

namespace Circuit
open Compression
open scoped Classical
variable {B : Type} [CommRing B] {ι κ τ α : Type} {s m D n j e a b R : ℕ}
open SignReserve Schedule Input
variable {mode : Option ℤ}
variable {G T : ℤ[X]} {A : ℝ[X]} {l : Book} {y : Data}
open Cost

theorem actual_z (h : LeanBook D l) (hd : 0 < D) (long : D ≤ n) (hp : G.Monic)
    (mode : Option ℤ) (T : ℤ[X]) :
    storedZ G T n D mode l =
      T + AdjoinRoot.modByMonicHom hp
       (match mode with
        | none => AdjoinRoot.mk G (first D l)
        | some σ => AdjoinRoot.mk G (first D l) +
            AdjoinRoot.mk G (C σ)*rear (AdjoinRoot.mk G) n D (first D l)) := by
  have e := fast_mix (AdjoinRoot.mk G) long (first D l) (first_short h hd) mode
  rw [first_mix] at e
  cases mode <;> dsimp only at e ⊢ <;> rw [← e,AdjoinRoot.modByMonicHom_mk] <;> rfl

theorem actual_r (h : LeanBook D l) (long : 100*D^7 ≤ n) (hp : A.Monic)
    (rc : A ∣ A.reverse) (low : (rSum n D mode l).natDegree < n) :
    rSum n D mode l %ₘ A = readList A n D n mode l := by
  rw [readList_eq h long hp rc le_rfl,clip_end low]

theorem actual_stored (h : LeanBook D l) (long : 100*D^7 ≤ n) (hp : G.Monic)
    (rc : G.map toReal ∣ (G.map toReal).reverse)
    (low : (rSum n D mode l).natDegree < n) (E : ℝ[X]) :
    storedR G E n D mode l = E + readList (G.map toReal) n D n mode l := by
  rw [storedR,actual_r h long (hp.map toReal) rc low]

theorem actual_head (h : Reduced n D y) (hd : D < n) (hp : G.Monic) (mode : Option ℤ) :
    Data.integer n D mode y %ₘ G =
      AdjoinRoot.modByMonicHom hp
        (emptyRun (AdjoinRoot.mk G) n mode +
          (match mode with
           | none => AdjoinRoot.mk G (y.early + first D y.logs)
           | some σ => AdjoinRoot.mk G (y.early + first D y.logs) +
               AdjoinRoot.mk G (C σ)*rear (AdjoinRoot.mk G) n (D+1) (y.early + first D y.logs))) := by
  have sm : (first D y.logs).natDegree ≤ D := by
    rcases D.eq_zero_or_pos with z|p
    · have eq : y.logs = [] := List.length_eq_zero_iff.mp (by have := h.small.1; omega)
      simp [eq,first]
    · exact (first_short h.small p).le
  exact short_entry hp hd _ (Nat.lt_succ.mpr ((natDegree_add_le _ _).trans (max_le h.short sm))) mode

end Circuit

end
end LocalXII
