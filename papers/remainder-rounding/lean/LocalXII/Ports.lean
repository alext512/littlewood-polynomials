import LocalXII.Backward

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Cost
open SignReserve Schedule Compression
open scoped Classical
variable {n d s j D u v q b : ℕ} {m g : ℕ → ℕ} {mode : Option ℤ}
  {L P G T : ℤ[X]} {A B W : ℝ[X]} {x y : ℝ}
variable {a i w : ℕ} {σ : ℤ} {t r f z : Vec G}
def borderBits (D n b : ℕ) := 16 * (b + mapBits D n + mapBits D (2*n) + 1)

theorem port_ordinary (p : Port b f) (h : Signed L d) (c : GcdOf L d G)
    (dd : d ≤ D) (rank : D ≤ n) (le : a ≤ n) :
    Port (borderBits D n b) (ordinaryCut G a f) := by
  have z := (signed_circles h c dd (fun _ => 0)).1
  have point := on_center z le
  exact (point.add (((p.sub point).half.snap h c dd rank le).doubled)).mono
    (by unfold borderBits; omega)

theorem port_middle (p : Port b f) (e : Port b t)
    (h : Signed L d) (c : GcdOf L d G) (dd : d ≤ D) (rank : D ≤ n)
    (le : a ≤ n) (u : Bit σ) :
    Port (borderBits D n b) (middle G a σ t f) := by
  have z := (signed_circles h c dd (fun _ => 0)).1
  have low := (p.sub e).quarter.snap h c dd rank le
  have inv := (low.mirror z (by omega : D ≤ 2*n) (by omega : a+a ≤ 2*n)).unit u
  exact (e.add (low.sub inv).doubled).mono (by unfold borderBits; omega)

theorem port_boundary (p : Port b f) (e : Port b t)
    (h : Signed L d) (c : GcdOf L d G) (dd : d ≤ D) (rank : D ≤ n)
    (le : a ≤ n) (val : ∀ σ, mode = some σ → Bit σ) (i : ℕ) :
    Port (borderBits D n b) (boundary G mode i t a f) := by
  unfold boundary
  split
  · exact port_zero _ _
  split
  · cases mode with
    | none => exact p.mono (by unfold borderBits; omega)
    | some σ => exact port_middle p e h c dd rank (by omega) (val σ rfl)
  · exact port_ordinary p h c dd rank le

def localBits (D n b : ℕ) := 2*borderBits D n b + 2*mapBits D (2*n) + 2

theorem port_target (f' : Port b f) (r' : Port b r) (e : Port b t)
    (h : Signed L d) (c : GcdOf L d G) (dd : d ≤ D) (rank : D ≤ n)
    (la : a ≤ n) (lb : i ≤ n) (val : ∀ σ, mode = some σ → Bit σ) (j : ℕ) :
    Port (localBits D n b) (toR (localTarget G a (boundary G mode j t a f)
      (boundary G mode j t i r))) := by
  have x := port_boundary f' e h c dd rank la val j
  have y := port_boundary r' e h c dd rank lb val j
  have u := ((y.sub x).back h c dd rank la).floor 0 le_rfl (by norm_num)
  simp only [add_zero] at u
  exact u.mono (by unfold localBits; omega)

end Cost

end
end LocalXII
