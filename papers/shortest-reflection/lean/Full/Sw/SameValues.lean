import Sw.Prescribe

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Sieve Reflection
set_option exponentiation.threshold 6000000

variable {p a m j t u i : ℕ} {v z f : Word}

theorem bin_multiple (hp : Nat.Prime p) (e : m = p^(a+1))
    (l : t < m-1) (c : ℤ) :
    (p:ℤ) ∣ ∑ i ∈ range m, c*(i.choose t:ℤ) := by
  rw [←mul_sum,totals]
  apply dvd_mul_of_dvd_right
  apply Int.ofNat_dvd.mpr
  rw [e,pow_succ']
  apply Rays.one_factor hp ⟨_,rfl⟩ (Nat.succ_pos _)
  rw [←pow_succ',←e]
  omega

theorem same_sums (v : Word) (c : ℤ) (hv : ∀ i < m, v i % p = c % p)
    (hp : Nat.Prime p) (e : m = p^(a+1)) (l : t < m-1) :
    (p:ℤ) ∣ ∑ i ∈ range m, v i*(i.choose t:ℤ) := by
  have b := bin_multiple hp e l c
  suffices d : (p:ℤ) ∣ (∑ i ∈ range m, v i * (i.choose t:ℤ)) -
      ∑ i ∈ range m, c*(i.choose t:ℤ) by exact (dvd_sub_left b).mp d
  rw [←sum_sub_distrib]
  refine dvd_sum fun i hi => ?_
  rw [← sub_mul]
  exact dvd_mul_of_dvd_left (Int.modEq_iff_dvd.mp (show c ≡ v i [ZMOD p]
    from (hv i (mem_range.mp hi)).symm)) _

theorem common_label (hp : Nat.Prime p) (e : m = p^(a+1))
    (h : ∀ t < m-1, (p:ℤ) ∣ ∑ i ∈ range m, v i*(i.choose t:ℤ)) (l : j < m) :
    v j % p = v (m-1) % p := by
  let c := v (m-1)
  have f : ∀ t < m, ∑ i ∈ range m, ((v i-c:ℤ):ZMod p)*(i.choose t:ZMod p) = 0 := by
    intro t ht
    rcases Nat.lt_or_eq_of_le (Nat.le_sub_one_of_lt ht) with lt|rfl
    · have b := dvd_sub (h t lt) (bin_multiple hp e lt c)
      rw [←sum_sub_distrib] at b
      simp_rw [←sub_mul] at b
      simpa only [Int.cast_sum,Int.cast_mul,Int.cast_natCast] using
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr b
    apply sum_eq_zero
    intro i hi
    have := mem_range.mp hi
    by_cases q : i=m-1
    · rw [q,show v (m-1)-c = 0 from sub_self _,Int.cast_zero,zero_mul]
    rw [Nat.choose_eq_zero_of_lt (by omega : i < m-1),Nat.cast_zero,mul_zero]
  have z0 := inject_triangular (m:=m) (fun i => ((v i-c:ℤ):ZMod p)) f j l
  have d := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp z0
  exact (Int.modEq_iff_dvd.mpr d).symm

end
end Shortest.Frequency
