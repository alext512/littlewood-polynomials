import LocalXII.SelectionE
import LocalXII.Hasse

namespace LocalXII
open Polynomial Finset Arithmetic
noncomputable section

namespace Spec

variable {n k d j g t : ℕ}

theorem b_even (hk : 0 < k) (pp : IsPrimePow (2*g)) :
    b n k (2*g) ≤ (r n k - 1)/g := by
  have gp : 0 < g := Nat.pos_of_ne_zero (by intro h; have := pp.pos; omega)
  have rp := r_pos n k
  have bound := b_bound (n:=n) hk pp
  rw [score_dyad pp,logTwoRate,lt_div_iff₀ (by positivity),mul_right_comm] at bound
  have lo : logTwoRate k (r n k) ≤ rate n k := (lowB n hk).trans (le_max_left _ _)
  rw [logTwoRate,div_le_iff₀ (by positivity),mul_comm (rate n k)] at lo
  have h := lt_of_mul_lt_mul_right (bound.trans_le lo) (rate_pos n hk).le
  have h' : (b n k (2*g))*g < r n k := by exact_mod_cast h
  exact (Nat.le_div_iff_mul_le gp).mpr (by omega)

def dyadPolynomial (u : ℕ) : ℤ[X] :=
  ∏ g ∈ dyads u, cyclotomic (2*g) ℤ ^ (u/g)

theorem dyad_reduce (u : ℕ) :
    (dyadPolynomial u).map modTwo = (X-1)^spend u := by
  rw [dyadPolynomial,Polynomial.map_prod,spend,← prod_pow_eq_pow_sum]
  exact prod_congr rfl fun g hg => by
    rw [Polynomial.map_pow,map_cyclotomic,reduce_dyad (mem_dyads.mp hg).2.2,pow_mul]

def enclosure (n k t : ℕ) : ℤ[X] :=
  ((X-1)^k * dyadPolynomial (r n k-1)) * (ones ℤ t)^k

theorem enclosed (n' : n = t*T n) (hk : 0 < k) (d : ℕ) :
    cyclotomic d ℤ ^ b n k d ∣ enclosure n k t := by
  unfold enclosure
  by_cases hd : d = 1
  · rw [hd,b_one,cyclotomic_one]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  by_cases z : b n k d = 0
  · simp [z]
  have pos := Nat.pos_of_ne_zero z
  have pp := (b_act hk hd pos).1
  by_cases even : 2 ∣ d
  · obtain ⟨g,rfl⟩ := even
    have le := b_even (n:=n) hk pp
    have gp : 0 < g := Nat.pos_of_ne_zero (by intro h; have := pp.pos; omega)
    have fit : g ≤ r n k - 1 := by
      simpa only [one_mul] using (Nat.le_div_iff_mul_le gp).mp (show 1 ≤ (r n k - 1) / g from pos.trans_le le)
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      ((pow_dvd_pow _ le).trans (dvd_prod_of_mem (fun x => cyclotomic (2*x) ℤ ^ ((r n k-1)/x)) (mem_dyads.mpr ⟨gp,fit,pp⟩))) _) _
  · have div := b_odd hk hd pos even
    have odd : d.Coprime (T n) :=
      (Nat.coprime_two_right.mpr (Nat.not_even_iff_odd.mp (mt even_iff_two_dvd.mp even))).pow_right _
    have dt := odd.dvd_of_dvd_mul_right (n' ▸ div : d ∣ t * T n)
    exact dvd_mul_of_dvd_right
      ((pow_dvd_pow _ (b_size n d hk)).trans
        (pow_dvd_pow_of_dvd (cyclotomic_dvd_geom_sum_of_dvd ℤ dt hd) k)) _

end Spec

end
end LocalXII
