import LocalXII.GridQ
import LocalXII.Account

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Cost
open SignReserve Schedule Compression
open scoped Classical
variable {n d s j D u v q b : ℕ} {m g : ℕ → ℕ} {mode : Option ℤ}
  {L P G T : ℤ[X]} {A B W : ℝ[X]} {x y : ℝ}
variable {U V J : ℤ[X]} {bad : Option ℂ} {e : Entry} {l : Book}
/-- Extra magnitude bits for one row, excluding the previous book. -/
def slope (D n : ℕ) :=
  mapBits D n + 4 + ink D + draw D + ticketBits D + hiss D

structure Affordable (b D n : ℕ) (e : Entry) : Prop where
  aim : Height b e.A
  selected : Bits b e.U
  inverse : Bits b e.V
  edit : Bits b (e.inc D)
  field : Height b (e.diff D n)

theorem Affordable.mono (a : Affordable u D n e) (h : u ≤ v) : Affordable v D n e :=
  ⟨a.aim.mono h,a.selected.mono h,a.inverse.mono h,a.edit.mono h,a.field.mono h⟩

structure Expenses (b D n : ℕ) (mode : Option ℤ) (l : Book) : Prop where
  z : Bits b (zSum n D mode l)
  r : Height b (rSum n D mode l)
  fitZ : (zSum n D mode l).natDegree < n
  fitR : (rSum n D mode l).natDegree < n
  all : ∀ e ∈ l, Affordable b D n e

theorem Expenses.mono (p : Expenses u D n mode l) (h : u ≤ v) : Expenses v D n mode l :=
  ⟨p.z.mono h,p.r.mono h,p.fitZ,p.fitR,fun _ e => (p.all _ e).mono h⟩

theorem Expenses.cons (p : Expenses b D n mode l)
    (val : ∀ σ, mode = some σ → Bit σ) (sm : Small D e)
    (long : 100*D^7 ≤ n) (a : Affordable b D n e) :
    Expenses (b+2) D n mode (e::l) := by
  have pos := mem_Icc.mp sm.mem
  have h := (long_enough (pos.1.trans pos.2) long).1
  refine ⟨(p.z.mono (Nat.le_succ _)).add (a.edit.mix n val),
    (p.r.mono (Nat.le_succ _)).add (a.field.mix n val),
    (natDegree_add_le _ _).trans_lt (max_lt p.fitZ (mix_deg (sm.tiny.trans_le (by omega)) mode)),
    (natDegree_add_le _ _).trans_lt (max_lt p.fitR (mix_deg (sm.fits long) mode)),?_⟩
  intro t ht
  rcases List.mem_cons.mp ht with rfl|prior
  · exact a.mono (by omega)
  · exact (p.all _ prior).mono (by omega)

end Cost

end
end LocalXII
