import Sw.FiberMove

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Fibers
open Rays

variable {p j d m i h a n b k : ℕ} {u : Word} {A B : ℤ[X]} {ζ : ℂ}

open Reflection

theorem signs_live (hp : Nat.Prime p) (e : d=p^(j+1)) (s : Signs n u) (nd : ¬d ∣ n) :
    ¬ phi d ∣ poly n u := by
  intro g
  let m := p^j
  have pm : 0 < m := pow_pos hp.pos j
  have eq : d=p*m := by rw [e,pow_succ']
  have pd := (show 2*m ≤ d by rw [eq]; exact Nat.mul_le_mul_right _ hp.two_le)
  have pd' : 0 < d := by omega
  have a : 0 < n % d := Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero nd)
  have b := Nat.mod_lt n pd'
  let i := n%d-m
  have hi : i+m < d := by unfold i; omega
  have eq' := move hp (m:=m) (j:=j) rfl eq hi g
  have z (x : ℕ) (hx : x < d) :
      slot d x (poly n u)%2 = ((n/d + if x < n%d then 1 else 0 : ℕ):ℤ)%2 := by
    have H := (row_capacity s pd' hx).2.2
    rw [size_split n pd' hx,←row_slot,show Shortest.weight u 0=u by funext l; simp [Shortest.weight]] at H
    omega
  have left := z i (by omega)
  have right := z (i+m) hi
  rw [eq',if_pos (show i < n%d by unfold i; omega)] at left
  rw [if_neg (show ¬i+m < n%d by unfold i; omega)] at right
  omega

theorem norm_reserve (hp : Nat.Prime p) (e : d=p^(j+1))
    (live : ¬phi d ∣ A) (ord : (X-1)^k ∣ A) :
    (p:ℝ)^k ≤ Conjugates.size d A := by
  have dv := (Factors.signed_base d).2.pow k
  have h := Conjugates.monotone (by rw [e]; exact pow_pos hp.pos _) (dv.right ord) live
  rw [Conjugates.pow_size,Conjugates.priced hp e] at h
  exact h

end Fibers

end
end Shortest.Frequency
