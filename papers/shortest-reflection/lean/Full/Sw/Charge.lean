import Sw.Character

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

def charge (c : ℕ) := lg (toll c)
def band (L : ℕ) := (orders L).erase 1

variable {d e t L p m : ℕ}

theorem mem_band : d ∈ band L ↔ 1 < d ∧ d ≤ L := by
  rw [band,mem_erase,orders_mem]; omega

theorem mem_divs (pd : 0 < d) : t ∈ d.divisors.erase 1 ↔ 1 < t ∧ t ∣ d := by
  refine ⟨fun h => ⟨large_divisor h,(Nat.mem_divisors.mp (mem_erase.mp h).2).1⟩,
    fun h => mem_erase.mpr ⟨h.1.ne',Nat.mem_divisors.mpr ⟨h.2,pd.ne'⟩⟩⟩

theorem charge_nonneg (d : ℕ) : 0 ≤ charge d := lg_pos _

theorem charge_sum (pd : 0 < d) : ∑ t ∈ d.divisors.erase 1, charge t = lg d := by
  unfold charge
  rw [← lg_prod (fun i hi => toll_pos (large_divisor hi)),toll_prod pd]

theorem charge_pow (hp : Nat.Prime p) (j : ℕ) : charge (p^(j+1)) = lg p := by
  rw [charge,toll_prime hp]

theorem charge_active (h : 1 < d) (c : charge d ≠ 0) :
    ∃ p j : ℕ, Nat.Prime p ∧ d = p^(j+1) ∧ charge d = lg p := by
  rcases toll_cases h with z|⟨p,j,P,b,g⟩
  · exact (c (by rw [charge,z,lg_one])).elim
  · exact ⟨p,j,P,b,by rw [charge,g]⟩

theorem charge_le (h : 1 < d) : charge d ≤ lg d := by
  rw [← charge_sum (by omega : 0 < d)]
  exact single_le_sum (f:=charge) (fun i _ => charge_nonneg i)
    ((mem_divs (by omega)).mpr ⟨h,dvd_refl _⟩)

theorem charge_factor (h : 1 < d) (div : d ∣ e) (ce : charge e ≠ 0) (pe : 0 < e) :
    charge d = charge e := by
  obtain ⟨p,j,hp,eq,hc⟩ := charge_active (h.trans_le (Nat.le_of_dvd pe div)) ce
  rw [eq] at div
  obtain ⟨i,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp div
  cases i with
  | zero => simp at h
  | succ i => rw [charge_pow hp,hc]

theorem charge_desc (h : 1 < d) (div : d ∣ e) (pe : 0 < e) :
    charge e ≤ charge d := by
  by_cases z : charge e = 0
  · rw [z]; exact charge_nonneg _
  · rw [charge_factor h div z pe]

theorem charge_tot (h : 1 < d) (c : charge d ≠ 0) : d ≤ 2*d.totient := by
  obtain ⟨p,j,hp,rfl,_⟩ := charge_active h c
  rw [Nat.totient_prime_pow hp (Nat.succ_pos j),Nat.succ_sub_one,pow_succ,
    mul_left_comm 2]
  exact Nat.mul_le_mul_left _ (by have := hp.two_le; omega)

theorem up_round (m : ℕ) (p : 0 < t) : (up m t:ℝ) ≤ m/(t:ℝ) + 1 := by
  have b : up m t * t ≤ m + t :=
    le_trans (Nat.div_mul_le_self (m+t-1) t) (Nat.sub_le _ _)
  rw [← sub_le_iff_le_add,le_div_iff₀ (by positivity),sub_mul,one_mul,sub_le_iff_le_add]
  exact_mod_cast b

end
end Shortest.Frequency
