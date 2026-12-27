import LocalXII.Expenses

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Cost
open SignReserve Schedule Compression
open scoped Classical
variable {n d s j D u v q b : ℕ} {m g : ℕ → ℕ} {mode : Option ℤ}
  {L P G T : ℤ[X]} {A B W : ℝ[X]} {x y : ℝ}
variable {U V J : ℤ[X]} {bad : Option ℂ} {e : Entry} {l : Book}
theorem gap_bound (hp : Circle D G) (hz : Bits b T) (hr : Height b W)
    (u : Expenses b D n mode l) :
    Height (b+mapBits D n+2)
      (gap mode (storedZ G T n D mode l) (storedR G W n D mode l)) := by
  have sm : |half mode| ≤ 1 := by cases mode <;> norm_num [half,abs_le]
  have z := (hz.mono (Nat.le_add_right b _)).add (u.z.rem hp u.fitZ.le)
  have w := (hr.mono (Nat.le_add_right b _)).add (u.r.rem hp u.fitR.le)
  exact (w.sub z).lin sm

def line (G T : ℤ[X]) (W : ℝ[X]) (n D : ℕ) (mode : Option ℤ) (l : Book)
    (s : ℕ) (g : ℕ → ℕ) (U V : ℤ[X]) : Entry :=
  ⟨s,g,gap mode (storedZ G T n D mode l) (storedR G W n D mode l),U,V⟩

theorem next_bound (hp : Circle D G) (hz : Bits b T) (hr : Height b W)
    (u : Expenses b D n mode l) (val : ∀ σ, mode = some σ → Bit σ)
    (long : 100*D^7 ≤ n)
    (fit : (layers D (before g s)).natDegree ≤ D)
    (sm : Small D (line G T W n D mode l s g U V))
    (p : Rounding s D (before g s) (line G T W n D mode l s g U V).A bad U V) :
    Expenses (b+slope D n) D n mode (line G T W n D mode l s g U V :: l) := by
  let c := b+mapBits D n+2+ink D+draw D+ticketBits D+hiss D
  have typ := mem_Icc.mp sm.mem
  have nn := (long_enough (typ.1.trans typ.2) long).1
  have a : Height (b+mapBits D n+2) (line G T W n D mode l s g U V).A :=
    gap_bound hp hz hr u
  have ok : Affordable c D n (line G T W n D mode l s g U V) :=
    ⟨a.mono (by unfold c; omega),
     (draw_bound sm.mem sm.arg a p).mono (by unfold c; omega),
     (ticket_bound sm.mem fit p.inverse).mono (by unfold c; omega),
     (ink_bound sm.mem sm.arg fit a p).mono (by unfold c; omega),
     (sound_height sm.mem sm.mass p (by omega : 2 ≤ n)).mono (by unfold c; omega)⟩
  exact (((u.mono (by unfold c; omega : b ≤ c))).cons val sm long ok).mono
    (by unfold slope c; omega)

end Cost

end
end LocalXII
