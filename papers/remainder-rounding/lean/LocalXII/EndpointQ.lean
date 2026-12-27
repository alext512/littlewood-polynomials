import LocalXII.Ports
import LocalXII.UseE
import LocalXII.FullE

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Cost
open SignReserve Schedule Compression
open scoped Classical
variable {n d s j D u v q b : ℕ} {m g : ℕ → ℕ} {mode : Option ℤ}
  {L P G T : ℤ[X]} {A B W : ℝ[X]} {x y : ℝ}
variable {cst w i k j : ℕ} {a : Data} {oracle : ℕ → Vec G}
  {H : ℕ → ℤ} {W₀ : ℕ → ℝ} {M δ : ℝ}
def terminal (G : ℤ[X]) (mode : Option ℤ) (n D w i : ℕ) (a : Data)
    (oracle : ℕ → Vec G) :=
  let t := tip G n (a.early + first D a.logs)
  let r := fun j => Schedule.update G mode a n D (ask w n i mode j) (oracle (ask w n i mode j))
  let call := fun j => boundary G mode (extent n mode) t (ask w n i mode j) (r j)
  localTarget G (ask w n i mode 0) (call 0) (call 1)

theorem endpoints (p : Signed L d) (c : GcdOf L d G) (dd : d ≤ D)
    (red : Reduced n D a) (long : 100*D^7 ≤ n) (h : StoredQ D n mode a u v q)
    (val : ∀ σ, mode = some σ → Bit σ)
    (f : ∀ j ≤ 1, SignReserve.Short cst (Schedule.update G mode a n D
      (ask w n i mode j) (oracle (ask w n i mode j)))) :
    let b := max (u+3+mapBits D n) cst
    Port (localBits D n b) (toR (terminal G mode n D w i a oracle)) := by
  let z := (signed_circles p c dd (fun _ => 0)).1
  have sm : D < n := by have := (long_enough (p.pos.trans_le dd) long).1; have := p.pos; omega
  have tips := h.tip_bits z val sm red
  have fit (j) : ask w n i mode j ≤ n := (cut_le _ _ _).trans (Input.extent_le _ _)
  exact port_target (port_in ((f 0 (by decide)).weaken (le_max_right _ _)))
    (port_in ((f 1 le_rfl).weaken (le_max_right _ _))) (port_in (tips.weaken (le_max_left _ _)))
    p c dd sm.le (fit 0) (fit 1) val _

end Cost

end
end LocalXII
