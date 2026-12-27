import LocalXII.LaunchQ
import LocalXII.PlanD

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Cost
open SignReserve Schedule Compression
open scoped Classical
variable {n d s j D u v q b : ℕ} {m g : ℕ → ℕ} {mode : Option ℤ}
  {L P G T : ℤ[X]} {A B W : ℝ[X]} {x y : ℝ}
open Input
variable {U V J : ℤ[X]} {a : Data}
theorem signed_circles (h : Signed L d) (c : GcdOf L d G) (dd : d ≤ D) (m : ℕ → ℕ) :
    Circle D G ∧ Circle D (joint m G D) := by
  have gt := spectrum_eq h c dd
  have rank : (layers D (LocalXII.spectrum G)).natDegree ≤ D := by
    rw [gt]; exact (c.rank h).2.trans dd
  refine ⟨gt ▸ products _ rank,products _ ?_⟩
  exact (natDegree_le_of_dvd (common_layers _ _ _).output (layers_monic _ _).ne_zero).trans rank

theorem plan_cost (h : Signed L d) (c : GcdOf L d G) (dd : d ≤ D)
    (val : ∀ σ, mode = some σ → Bit σ) (long : 100*D^7 ≤ n)
    (size : T.natDegree ≤ n) (z : Bits b T) {p : Vec G} (hr : ∀ i, |p i| ≤ 2^b)
    (red : Reduced n D a) (plan : Plan m n D mode G T p a) :
    Stored (recordBits (b+mapBits D n) D n) D n mode a := by
  obtain ⟨cg,cp⟩ := signed_circles h c dd m
  have rank : (layers D (LocalXII.spectrum G)).natDegree ≤ D := by
    rw [spectrum_eq h c dd]; exact cg.size
  have ht : Height b (toWord G p) := by
    intro i
    rw [toWord,Compression.site]
    split
    next => exact hr _
    next => rw [abs_zero]; positivity
  exact starter cp cg (h.pos.trans_le dd) val long rank
    (natDegree_modByMonic_le_left.trans size) (z.rem cp size)
    (ht.mono (Nat.le_add_right _ _)) red plan

theorem Stored.integer (val : ∀ σ, mode = some σ → Bit σ) (low : D < n)
    (red : Reduced n D a) (c : Stored b D n mode a) :
    Bits (b+3) (Data.integer n D mode a) := by
  rw [Data.integer,Input.mix_add,first_mix,← add_assoc]
  have hd := head_size (by omega) val (red.short.trans_lt low) c.head
  exact hd.2.add (c.entries.z.mono (by omega))

end Cost

end
end LocalXII
