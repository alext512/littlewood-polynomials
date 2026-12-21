import Sw.SharpCap
import Sw.Inverse

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Neighbor
open Symmetry

variable {L n k q d e p i j b t G D h : ℕ} {a : Seq ℂ}
  {m μ : ℕ → ℕ} {s : Finset ℕ} {H : ℝ}

/-- For e strictly below d use the actual totient ratio. -/
def payAt (d e k : ℕ) :=
  if e ∣ d then toll (d/e)^up (e.totient*k) d.totient
  else if d ∣ e then toll (e/d)^k else 1

theorem at_one (hp : Nat.Prime p) (eq : d = p^(j+1)) (k : ℕ) :
    Pays d (phi 1 ^ k) (payAt d 1 k) := by
  rw [payAt,if_pos (one_dvd _),Nat.div_one,Nat.totient_one,one_mul,
    show toll d = p from eq.symm ▸ toll_prime hp j,phi,cyclotomic_one]
  unfold Pays
  rw [Nat.cast_pow,map_pow]
  exact regular_cost hp eq k

theorem power (hp : Nat.Prime p) (eq : d = p^(j+1)) (l : i < j) (k : ℕ) :
    Pays d (phi (p^(i+1)) ^ k) (payAt d (p^(i+1)) k) := by
  have dv : p^(i+1) ∣ d := by rw [eq]; exact pow_dvd_pow _ (by omega)
  have pd : 0 < d := by rw [eq]; exact pow_pos hp.pos _
  have fx : d/(p^(i+1)) = p^(j-i-1+1) := by
    apply Nat.div_eq_of_eq_mul_left (pow_pos hp.pos _)
    rw [eq,← pow_add]
    congr 1
    omega
  rw [payAt,if_pos dv,fx,toll_prime hp]
  unfold Pays
  rw [Nat.cast_pow,map_pow]
  exact primary_cost hp eq l ((up_le (Nat.totient_pos.mpr pd)).mp le_rfl)

theorem eligible (hp : Nat.Prime p) (eq : d = p^(j+1)) (pe : 0 < e)
    (ne : e ≠ d) (k : ℕ) :
    Pays d (phi e ^ k) (payAt d e k) ∧ 0 < payAt d e k := by
  have pd : 0 < d := eq.symm ▸ pow_pos hp.pos _
  by_cases f : e ∣ d
  · have g := f
    rw [eq] at g
    obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow hp).mp g
    constructor
    · cases i with
      | zero => rw [pow_zero]; exact at_one hp eq _
      | succ i =>
        have : i ≠ j := by rintro rfl; exact ne eq.symm
        exact power hp eq (by omega) _
    rw [payAt,if_pos f]
    exact pow_pos (toll_pos (large_quot f pd ne)) _
  simpa only [price,payAt,if_neg f] using choice pd pe ne k

end Neighbor

end
end Shortest.Frequency
