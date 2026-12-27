import LocalXII.PinnedRows
import LocalXII.CanonicalD

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Reader
open SignReserve Schedule Compression Circuit
open scoped Classical
variable {P H L G T : ℤ[X]} {A B W E : ℝ[X]} {n d D i b w j r s k : ℕ} {mode : Option ℤ}
  {m g : ℕ → ℕ} {l : Book} {e : Entry} {x y : Data}

def power (P : ℤ[X]) (i : ℕ) :=
  raisedAt (AdjoinRoot.mk P X) i i

theorem power_eq (P : ℤ[X]) (i : ℕ) :
    power P i = AdjoinRoot.mk P (X^i) := by
  rw [power,_root_.map_pow]
  exact (Circuit.compact _ le_rfl).1

def backward (P V : ℤ[X]) (n : ℕ) :=
  ∑ j ∈ range (V.natDegree+1), AdjoinRoot.mk P (C (V.coeff j)) * power P (revAt (n-1) j)

theorem backward_eq (P V : ℤ[X]) (n : ℕ) :
    backward P V n = AdjoinRoot.mk P (reflect (n-1) V) := by
  conv_rhs => rw [← pack_back (Nat.lt_succ_self V.natDegree), pack, distribute,_root_.map_sum]
  exact sum_congr rfl fun j _ => by rw [power_eq,reflect_C_mul_X_pow,_root_.map_mul]

def blend (P V : ℤ[X]) (n : ℕ) : Option ℤ → AdjoinRoot P
  | none => AdjoinRoot.mk P V
  | some σ => AdjoinRoot.mk P V + AdjoinRoot.mk P (C σ)*backward P V n

theorem blend_eq (P V : ℤ[X]) (n : ℕ) (mode : Option ℤ) :
    blend P V n mode = AdjoinRoot.mk P (mix n V mode) := by
  cases mode <;> simp only [blend,mix,backward_eq,_root_.map_add,_root_.map_mul,Int.cast_id]

def center (P V : ℤ[X]) (n : ℕ) (mode : Option ℤ) :=
  emptyRun (AdjoinRoot.mk P) n mode + blend P V n mode

theorem center_eq (P V : ℤ[X]) (n : ℕ) (mode : Option ℤ) :
    center P V n mode = AdjoinRoot.mk P (Input.blank n mode + mix n V mode) := by
  rw [center,blend_eq,_root_.map_add,ev_blank]

def top (hp : P.Monic) (V : ℤ[X]) (n : ℕ) (mode : Option ℤ) :=
  AdjoinRoot.modByMonicHom hp (center P V n mode)

theorem top_eq (hp : P.Monic) (V : ℤ[X]) (n : ℕ) (mode : Option ℤ) :
    top hp V n mode = baseAt n mode P V := by
  rw [top,center_eq,AdjoinRoot.modByMonicHom_mk]
  rfl

def halfTip (hp : P.Monic) (n : ℕ) (V : ℤ[X]) :=
  fromWord P ((AdjoinRoot.modByMonicHom hp
    (runAt (AdjoinRoot.mk P X) n (n/2) + AdjoinRoot.mk P V)).map toReal)

theorem halfTip_eq (hp : P.Monic) (n : ℕ) (V : ℤ[X]) :
    halfTip hp n V = tip P n V := by
  rw [halfTip,← span_ones (n/2) (AdjoinRoot.mk P) (Nat.div_le_self n 2),
    ← _root_.map_add,AdjoinRoot.modByMonicHom_mk]
  rfl

end Reader

end
end LocalXII
