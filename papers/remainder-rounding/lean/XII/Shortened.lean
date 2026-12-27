import XII.Deletion
import XII.Geometric

/-! Exact A₀ and A₁, their monicity and the two factors surviving at the omitted root. -/
namespace XII
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

variable {P Q n k L r d t Z j : ℕ} {m : ℕ → ℕ} {B H G V U : ℤ[X]} {z : ℂ} {τ : ℝ}

def shortened (k Q j : ℕ) (m : ℕ → ℕ) :=
  cyclotomic Q ℤ^j * coRows (4*k) m Q

theorem Balanced.q_index (h : Balanced P Q r n k L) : Q ∈ Icc 1 (4*k) :=
  h.active_index h.right.pos (by rw [h.q_copies]; omega)

theorem Balanced.p_index (h : Balanced P Q r n k L) : P ∈ Icc 1 (4*k) :=
  h.active_index h.left.pos (h.down (dvd_mul_right _ _))

theorem higher_short (k Q j : ℕ) (m : ℕ → ℕ) :
    shortened k Q (j+1) m = cyclotomic Q ℤ * shortened k Q j m := by
  rw [shortened,shortened,pow_succ',mul_assoc]

theorem Deletion.split (h : Deletion P Q n k m) (hb : Balanced P Q r n k L) :
    layers (4*k) m = shortened k Q (r+2) m := by
  rw [split_row hb.q_index,h.at_Q hb]
  rfl

theorem Deletion.last_quotient (h : Deletion P Q n k m) (hb : Balanced P Q r n k L) :
    layers (4*k) m /ₘ cyclotomic Q ℤ = shortened k Q (r+1) m :=
  quotient_exact (cyclotomic.monic _ _) ((h.split hb).trans (higher_short _ _ (r+1) _))

theorem Deletion.first_quotient (h : Deletion P Q n k m) (hb : Balanced P Q r n k L) :
    layers (4*k) m /ₘ (cyclotomic Q ℤ)^2 = shortened k Q r m := by
  apply quotient_exact ((cyclotomic.monic _ _).pow _)
  rw [h.split hb,higher_short _ _ (r+1),higher_short,pow_two,mul_assoc]

theorem shortened_monic (k Q j : ℕ) (m : ℕ → ℕ) : (shortened k Q j m).Monic := by
  apply Monic.mul ((cyclotomic.monic _ _).pow _)
  exact monic_prod_of_monic _ _ (fun d _ => (cyclotomic.monic _ _).pow _)

theorem short_side (hd : d ∈ Icc 1 (4*k)) (he : d ≠ Q) (m : ℕ → ℕ) (j : ℕ) :
    cyclotomic d ℤ^m d ∣ shortened k Q j m :=
  dvd_mul_of_dvd_right (other_rows hd he m) _

theorem short_main (k Q j : ℕ) (m : ℕ → ℕ) :
    cyclotomic Q ℤ^j ∣ shortened k Q j m := dvd_mul_right _ _

theorem short_dvd (k Q j : ℕ) (m : ℕ → ℕ) :
    shortened k Q j m ∣ shortened k Q (j+1) m := by
  rw [higher_short]
  exact dvd_mul_left _ _

theorem alter_split (k Q r : ℕ) (m : ℕ → ℕ) (V U : ℤ[X]) :
    alter (4*k) m Q r V U =
      shortened k Q r m * V + shortened k Q (r+1) m * U := rfl

theorem alter_dvd (k Q r : ℕ) (m : ℕ → ℕ) (V U : ℤ[X]) :
    shortened k Q r m ∣ alter (4*k) m Q r V U :=
  dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left (short_dvd _ _ _ _) _)

theorem Deletion.smaller (h : Deletion P Q n k m) (hb : Balanced P Q r n k L) :
    cyclotomic Q ℤ^r * cyclotomic P ℤ^b n k P ∣ shortened k Q r m := by
  have he : P ≠ Q := fun e => hb.diff (congrArg Nat.minFac e)
  have hc := other_rows hb.p_index he m
  rw [h.pp hb.toPair hb.left] at hc
  exact mul_dvd_mul dvd_rfl ((pow_dvd_pow _ (hb.free hb.left).1).trans hc)

theorem Deletion.nonzero (h : Deletion P Q n k m) (hb : Balanced P Q r n k L)
    (hz : IsPrimitiveRoot z (P*Q)) :
    aeval z (shortened k Q r m) ≠ 0 := by
  have he : P*Q ≠ Q := fun e => hb.toPair.not_pp (e.symm ▸ hb.right)
  rw [shortened,_root_.map_mul,_root_.map_pow,coRows,map_prod]
  apply mul_ne_zero (pow_ne_zero _ (mixed_nonzero hb.right.pos he hz))
  apply prod_ne_zero_iff.mpr
  intro d hd
  by_cases hu : P*Q = d
  · subst d
    rw [h.missing hb.toPair,pow_zero,map_one]
    exact one_ne_zero
  rw [_root_.map_pow]
  exact pow_ne_zero _ (mixed_nonzero (mem_Icc.mp (mem_of_mem_erase hd)).1 hu hz)

end
end XII
