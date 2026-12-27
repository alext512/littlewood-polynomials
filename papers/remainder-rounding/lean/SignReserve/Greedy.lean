import SignReserve.Scan
import SignReserve.Choices
import SignReserve.Copies

namespace SignReserve
open Finset Polynomial

/-- Occupied sites from the supplied coefficient array. -/
def cover (w : ℕ → ℤ) (d n j t : ℕ) :=
  ((((range (d+1)).erase (edge d n j)).filter fun i => w i ≠ 0).image (hit d n j t))

def paint (w : ℕ → ℤ) (d n j t x : ℕ) : ℤ :=
  -w (edge d n j) * w ((x - base d n j t)/(t+1))

/-- The scan is total. Below the stated length the default need not be admissible. -/
def pick (w : ℕ → ℤ) (d n j : ℕ) (B : Finset ℕ) : ℕ :=
  (scan (fun t => Disjoint (cover w d n j t) B) (List.range (count d n))).getD 0

structure Layout (ι : Type) where
  mask : Finset ℕ
  sign : (ι → ℤ) → ℕ → ℤ

/-- The tail is installed first. No sign and no target enters the scan or its mask. -/
def install {ι : Type} (w : ℕ → ℤ) (d n : ℕ) (B : Finset ℕ) (j : ι → ℕ) :
    List ι → Layout ι
  | [] => ⟨∅,fun _ _ => 1⟩
  | i :: l =>
    let T := install w d n B j l
    let t := pick w d n (j i) (T.mask ∪ B)
    let A := cover w d n (j i) t
    ⟨A ∪ T.mask,fun c x => if x ∈ A then c i * paint w d n (j i) t x else T.sign c x⟩

variable {L G : ℤ[X]} {d n j t : ℕ} {B : Finset ℕ}

theorem cover_eq (L : ℤ[X]) (d n j t : ℕ) :
    cover L.coeff d n j t = sites L d n j t := rfl

theorem pick_spec (h : Signed L d) (size : 16*d^2*(B.card+1) ≤ n) (j : ℕ) :
    let t := pick L.coeff d n j B
    t < count d n ∧ Disjoint (cover L.coeff d n j t) B := by
  unfold pick
  cases eq : scan (fun t => Disjoint (cover L.coeff d n j t) B) (List.range (count d n)) with
  | none =>
    obtain ⟨t,ht⟩ := choice_exists h.pos size L j
    obtain ⟨le,away⟩ := chosen ht
    exact (scan_none eq t (List.mem_range.mpr le) away).elim
  | some t =>
    have me := scan_some eq
    exact ⟨List.mem_range.mp me.1,me.2⟩

theorem paint_hit (L : ℤ[X]) (d n j t i : ℕ) :
    paint L.coeff d n j t (hit d n j t i) = weight L d n j i := by
  simp only [paint,hit,Nat.add_sub_cancel_left,Nat.mul_div_cancel _ (Nat.succ_pos t),weight]

theorem paint_bit (h : Signed L d) {x : ℕ} (a : x ∈ cover L.coeff d n j t) :
    Bit (paint L.coeff d n j t x) := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp a
  rw [paint_hit]
  exact active_bit h i hi

theorem paint_eq (h : Signed L d) (g : GcdOf L d G) (ht : t < count d n) (j : ℕ) :
    ∑ i ∈ cover L.coeff d n j t, paint L.coeff d n j t i • column G i = column G j := by
  rw [cover_eq,sites,sum_image (hit_inj d n j t).injOn]
  simp only [paint_hit]
  exact copied h g ht j

end SignReserve
