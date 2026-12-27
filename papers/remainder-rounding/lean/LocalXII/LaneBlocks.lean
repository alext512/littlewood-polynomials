import LocalXII.Placement

namespace LocalXII
open Polynomial Finset SignReserve
noncomputable section

namespace Demo
open scoped Classical

namespace Tracks
attribute [local irreducible] Finset.univ
open scoped Classical
variable {F : Finset ℕ} {n a t i N : ℕ} {p j k : ℤ} {z : ℤ → ℤ}

variable {P : Batch → ℕ}

theorem lane4 (h : Lane z) (j : ℤ) :
    z j - z (j+1) - z (j+2) + z (j+3) = 0 := by
  obtain ⟨d,a⟩ := h
  have x := a j 1
  have y := a (j+1) 1
  rw [show (2:ℤ)*1 = 2 by norm_num] at x y
  rw [show j+1+2=j+3 by ring] at y
  linarith

theorem block_zero (h : Lane z) (n : ℕ) :
    ∑ i : Fin 4, pattern (4*n+i.val) * z (4*n+i.val:ℕ) = 0 := by
  have site (i : Fin 4) : pattern (4*n+i.val) = pattern i.val := by simp [pattern,Nat.add_mod]
  simp_rw [site]
  norm_num [Fin.sum_univ_succ,pattern]
  linarith [lane4 h ((4:ℤ)*n)]

theorem basic (h : Lane z) (n : ℕ) :
    ∑ i ∈ range (4*n), pattern i * z i = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,sum_range_add,ih,zero_add]
    exact (Fin.sum_univ_eq_sum_range (fun i => pattern (4*n+i)*z (4*n+i:ℕ)) 4).symm.trans
      (block_zero h n)

theorem image_grid {ι : Type} [Fintype ι] {g : ι × Fin 4 → ℕ}
    (hp : Function.Injective g) (f : ℕ → ℤ) (h : ∀ i, ∑ t : Fin 4, f (g (i,t)) = 0) :
    ∑ j ∈ univ.image g, f j = 0 := by
  rw [sum_image hp.injOn,Fintype.sum_prod_type]
  exact sum_eq_zero fun i _ => h i

theorem at_reserve (p : Layout P) (h : Lane z) :
    ∑ j ∈ reserve P, pattern j * z j = 0 :=
  image_grid (ι := Item) (g := idx P) p.unique (fun j => pattern j * z j)
    (fun i => block_zero h (spot P i).toNat)

theorem relation_sum (h : Lane z) (j u : ℤ) :
    ∑ i : Fin 11, -mask (i.val+1) * z (j + 2*(u*(i.val+1:ℤ))) = z j := by
  obtain ⟨d,h⟩ := h
  simp_rw [h]
  norm_num [Fin.sum_univ_succ,mask,pattern]
  ring

def slot (a : Anchor) (t : Fin 4) := 4*origin a + (t.val:ℤ)

def track (a : Anchor) : Fin 4 :=
  ⟨(aim a % 4).toNat,by omega⟩

theorem slot_track (a : Anchor) : slot a (track a) = aim a := by
  unfold slot track origin
  dsimp only
  omega

theorem position_read (p : Layout P) (b : Batch) (t : Fin 4) (f : Fin 11) :
    (idx P ((b,f),t):ℤ) =
      slot b.1 t + 2*(2 * orient b.1 * (P b:ℤ) * (f.val + 1:ℤ)) := by
  change ((4 * (spot P (b,f)).toNat + t.val:ℕ):ℤ) = _
  rw [Nat.cast_add,Nat.cast_mul,Int.toNat_of_nonneg (p.inside _).1]
  unfold spot center slot
  norm_num
  ring

theorem track_read (p : Layout P) (h : Lane z) (b : Batch) (t : Fin 4) :
    (∑ i : Fin 11, -mask (i.val+1) * z (idx P ((b,i),t))) = z (slot b.1 t) := by
  simp_rw [position_read p]
  exact relation_sum h _ _

end Tracks

end Demo

end
end LocalXII
