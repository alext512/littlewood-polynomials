import Sw.Position

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Block14

def SmallRows (s : ℕ) (z : Shortest.Word) := ∀ i < s, (31:ℤ) ∣ moment i z

variable {s : ℕ} {z : Shortest.Word}

theorem turned (low : SmallRows s z) (st : s < 31) (t : ℕ) (ht : t ≤ s) :
    moment t (rot 30 z) ≡ moment t z [ZMOD 31] := by
  cases t with
  | zero => simp [moment,rot_sum]
  | succ a =>
    have eq := once_sum (fun i => (i.choose (a+1):ℤ)) z
    have hd : (31:ℤ) ∣ (Nat.choose 31 (a+1):ℤ) :=
      Int.ofNat_dvd.mpr (by
        have hx := Rays.one_factor (by decide : Nat.Prime 31) (m:=1)
          ⟨0,rfl⟩ (i:=a+1) (by omega) (by omega)
        exact hx)
    rw [Nat.choose_eq_zero_of_lt (by omega : 0 < a+1),Nat.cast_zero,sub_zero] at eq
    have p : moment (a+1) (rot 30 z)+(Nat.choose 31 (a+1):ℤ)*z 30 =
        moment a z + moment (a+1) z := by
      simpa only [moment,Nat.choose_succ_succ,Nat.cast_add,add_mul,sum_add_distrib] using eq
    have q := dvd_mul_of_dvd_left hd (z 30)
    have := low a (by omega)
    rw [Int.modEq_iff_dvd]
    omega

theorem rotated (low : SmallRows s z) (st : s < 31) (u : ℕ) (hu : u ≤ 31) :
    ∀ t ≤ s, moment t (rot u z) ≡ moment t z [ZMOD 31] := by
  suffices hh : ∀ v ≤ 31, ∀ t ≤ s, moment t (rot (31-v) z) ≡ moment t z [ZMOD 31] from
    by simpa [Nat.sub_sub_self hu] using hh (31-u) (by omega)
  intro v hv
  induction v with
  | zero =>
    intro t _
    have he (i : ℕ) (hi : i ∈ range 31) : rot (31-0) z i = z i := by
      have := mem_range.mp hi
      rw [rot,show (i+(31-0))%31 = i by omega]
    unfold moment
    rw [sum_congr rfl (fun i hi => congrArg ((i.choose t:ℤ)*·) (he i hi))]
  | succ v ih =>
    have eq : rot (31-(v+1)) z = rot 30 (rot (31-v) z) := by
      funext i
      unfold rot
      congr 1
      omega
    have prev := ih (by omega)
    have valid : SmallRows s (rot (31-v) z) := by
      intro i hi
      rw [Int.dvd_iff_emod_eq_zero,show moment i (rot (31-v) z)%31 = moment i z%31
        from prev i hi.le]
      exact Int.dvd_iff_emod_eq_zero.mp (low _ hi)
    intro t ht
    rw [eq]
    exact (turned valid st t ht).trans (prev t ht)

theorem SmallRows.spin (low : SmallRows s z) (st : s < 31) (u : ℕ) (hu : u ≤ 31) :
    SmallRows s (rot u z) := by
  intro i hi
  rw [Int.dvd_iff_emod_eq_zero,show moment i (rot u z)%31 = moment i z%31
    from rotated low st u hu i hi.le]
  exact Int.dvd_iff_emod_eq_zero.mp (low _ hi)

end
end Shortest.Frequency
