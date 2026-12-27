import LocalXII.ImageZ

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Reader
open SignReserve Schedule Compression Circuit
open scoped Classical
variable {P H L G T : ℤ[X]} {A B W E : ℝ[X]} {n d D i b w j r s k : ℕ} {mode : Option ℤ}
  {m g : ℕ → ℕ} {l : Book} {e : Entry} {x y : Data}

open Input Direct Eliminate

def column (hp : P.Monic) (n i : ℕ) (mode : Option ℤ) :=
  AdjoinRoot.modByMonicHom hp (blend P (X^i) n mode)

theorem column_eq (hp : P.Monic) (n i : ℕ) (mode : Option ℤ) :
    column hp n i mode = foldedColumn P n mode i := by
  rw [column,blend_eq,AdjoinRoot.modByMonicHom_mk]
  rfl

def minusCenter (hp : P.Monic) (T : ℤ[X]) (n : ℕ) (mode : Option ℤ) :=
  AdjoinRoot.modByMonicHom hp (AdjoinRoot.mk P T - emptyRun (AdjoinRoot.mk P) n mode)

theorem minusCenter_eq (hp : P.Monic) (T : ℤ[X]) (n : ℕ) (mode : Option ℤ) :
    minusCenter hp T n mode = (T-blank n mode)%ₘ P := by
  rw [minusCenter,← ev_blank,← _root_.map_sub,AdjoinRoot.modByMonicHom_mk]

def system (hp : P.Monic) (T : ℤ[X]) (n : ℕ) (mode : Option ℤ) : Sheet :=
  fun i => ⟨fun j => (((column hp n j mode).coeff i:ℤ):F),
    (((minusCenter hp T n mode).coeff i / 2:ℤ):F)⟩

theorem system_eq (hp : P.Monic) (T : ℤ[X]) (n : ℕ) (mode : Option ℤ) :
    system hp T n mode = Direct.grid P T n mode := by
  funext i
  unfold system Direct.grid
  simp only [column_eq,minusCenter_eq]

def correction (hp : P.Monic) (T : ℤ[X]) (n : ℕ) (mode : Option ℤ) (V : ℤ[X]) :=
  AdjoinRoot.modByMonicHom hp (AdjoinRoot.mk P T - center P (2*V) n mode)

theorem correction_eq (hp : P.Monic) (T : ℤ[X]) (n : ℕ) (mode : Option ℤ) (V : ℤ[X]) :
    correction hp T n mode V = debt P T n mode V := by
  rw [correction,center_eq,← _root_.map_sub,AdjoinRoot.modByMonicHom_mk]
  rfl

def liftAt (hp : P.Monic) (T : ℤ[X]) (n : ℕ) (mode : Option ℤ) :=
  let v := encode P.natDegree (Eliminate.solve P.natDegree P.natDegree (system hp T n mode))
  2 * complete mode v (quarter P.natDegree (correction hp T n mode v))

theorem liftAt_eq (hp : P.Monic) (T : ℤ[X]) (n : ℕ) (mode : Option ℤ) :
    liftAt hp T n mode = Direct.early P T n mode := by
  simp only [liftAt,system_eq,correction_eq]
  rfl

end Reader

end
end LocalXII
