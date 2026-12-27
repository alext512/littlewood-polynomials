import LocalXII.ProductQ

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Cost
open SignReserve Schedule Compression
open scoped Classical
variable {n d s j D u v q b : ℕ} {m g : ℕ → ℕ} {mode : Option ℤ}
  {L P G T : ℤ[X]} {A B W : ℝ[X]} {x y : ℝ}

theorem fee_factor {t : ℕ} (hs : s ∈ Icc 1 D) (ht : t ∈ Icc 1 D) (b : ℕ → ℕ) :
    F167.factor b s t ≤ D^b t := by
  obtain ⟨p,h⟩ := mem_Icc.mp hs
  obtain ⟨r,z⟩ := mem_Icc.mp ht
  have pm : primeRatio s t ≤ D := by
    unfold primeRatio
    split
    next v =>
      have : 0 < t/s := Nat.div_pos (Nat.le_of_dvd r v.1) p
      exact (Nat.minFac_le this).trans ((Nat.div_le_self _ _).trans z)
    split
    next v =>
      have : 0 < s/t := Nat.div_pos (Nat.le_of_dvd p v.1) r
      exact (Nat.minFac_le this).trans ((Nat.div_le_self _ _).trans h)
    exact p.trans h
  have e : ⌈(b t:ℝ) * min 1 ((t.totient:ℝ) / s.totient)⌉₊ ≤ b t :=
    Nat.ceil_le.mpr (mul_le_of_le_one_right (by positivity) (min_le_left _ _))
  exact (Nat.pow_le_pow_left pm _).trans (Nat.pow_le_pow_right (p.trans h) e)

theorem fee_count (hs : s ∈ Icc 1 D) (count : ∑ t ∈ Icc 1 D, g t ≤ D) :
    fee g D s ≤ 2^(D*(D+D)) := by
  have p := mem_Icc.mp hs
  have hd := p.1.trans p.2
  have small : g s ≤ D :=
    (single_le_sum (f:=g) (fun _ _ => Nat.zero_le _) hs).trans count
  have f : ∏ t ∈ Icc 1 D, F167.factor g s t ≤ ∏ t ∈ Icc 1 D, D^g t :=
    Finset.prod_le_prod' fun t ht => fee_factor hs ht g
  rw [Finset.prod_pow_eq_pow_sum] at f
  apply (Nat.mul_le_mul (Nat.pow_le_pow_left p.2 _) f).trans
  rw [← pow_add,pow_mul]
  exact (Nat.pow_le_pow_right hd (Nat.add_le_add small count)).trans
    (Nat.pow_le_pow_left (Nat.lt_two_pow_self : D < 2^D).le _)

end Cost

end
end LocalXII
