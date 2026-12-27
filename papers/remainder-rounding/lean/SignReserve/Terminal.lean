import SignReserve.Tracks
import SignReserve.Gather

namespace SignReserve
open Finset Polynomial
noncomputable section

variable {L G : ℤ[X]} {d r q n : ℕ}

abbrev Fleet (V : ℕ → ZV r) (d q : ℕ) (B : Fin r → Fin n) :=
  (a : Option (Fin r)) → Track V q n d (anchor B a)

def total {V : ℕ → ZV r} {B : Fin r → Fin n} (t : Fleet V d q B) (u : ℕ) :=
  ∑ a, packet (t a) u

/-- All terminal coordinates are in the same window. Summing the real
errors cancels their aims exactly and gives an integral vector there. -/
theorem terminal (g : GcdOf L d G) (h : Signed L d) (s : Scale d G.natDegree q n)
    {B : Fin G.natDegree → Fin n} (t : Fleet (column G) d q B)
    (balance : (∑ a, (t a).aim) = 0) :
    ∃ c : Fin (width d q n) → ℤ, (∀ k, |c k| ≤ (bound d (width d q n) : ℤ)) ∧
      ∑ k, c k • column G (grid q (depth d q n) 0 k) = -total t (depth d q n) := by
  let U := depth d q n
  let p (x : Option (Fin G.natDegree) × Fin G.natDegree) :=
    start G.natDegree q n U (anchor B x.1) + x.2.val
  have P (x) : p x < width d q n :=
    lt_of_lt_of_le (Nat.add_lt_add_left x.2.isLt _) (s.inside le_rfl)
  have ep (x) : grid q U 0 (p x) = path _ q n (anchor B x.1) U x.2 := by
    simp [grid,path,block,p]
  refine move_window g h s.prime s.large s.fits U 0 ?_ p P _
    (fun x => -(t x.1).z U x.2) (fun x => (t x.1).e U x.2) ?_ ?_ (fun x => (t x.1).short U x.2)
  · rw [Fintype.card_prod,Fintype.card_option,Fintype.card_fin]
    rw [sq]
    exact Nat.mul_le_mul (Nat.add_le_add_right s.size _) (s.size.trans (Nat.le_succ _))
  · change (∑ x, -(t x.1).z U x.2 • column G (grid q U 0 (p x))) = -total t U
    simp only [ep,Fintype.sum_prod_type,neg_smul,sum_neg_distrib,total,packet,whole]
  · have eq := Finset.sum_congr (s₁:=univ) rfl
      (fun (a : Option (Fin G.natDegree)) _ => (t a).exact U)
    rw [sum_add_distrib,balance] at eq
    have e : (∑ a,drift (column G) q n (anchor B a) U ((t a).e U)) =
        -(∑ a, toR (packet (t a) U)) := by
      rw [eq_neg_iff_add_eq_zero, add_comm]
      exact eq
    have neg (x : ZV G.natDegree) : toR (-x) = -toR x := by ext; simp [toR]
    rw [neg,total,toR_sum]
    simp only [ep,Fintype.sum_prod_type]
    exact e

end
end SignReserve
