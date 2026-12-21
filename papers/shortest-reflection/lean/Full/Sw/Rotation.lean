import Sw.Parameters
import Block14.Decisive

/-! Rotating a block preserves its first binomial congruences. -/
namespace Shortest
open Finset

def rot (u : ℕ) (z : Word) (i : ℕ) := z ((i+u)%31)

def Low (z : Word) := ∀ b < 14, (31:ℤ) ∣ Block14.moment b z

theorem once_sum (f z : Word) :
    (∑ i ∈ range 31, f i * rot 30 z i) + (f 31-f 0)*z 30 =
      ∑ i ∈ range 31, f (i+1) * z i := by
  rw [sum_range_succ' _ 30, sum_range_succ _ 30]
  have he (i : ℕ) (hi : i ∈ range 30) : rot 30 z (i+1) = z i := by
    have := mem_range.mp hi
    rw [rot,show (i+1+30)%31 = i by omega]
  rw [sum_congr rfl (fun i hi => congrArg (f (i+1) * ·) (he i hi))]
  rw [rot,show (0+30)%31=30 by rfl]
  ring

theorem rot_sum (z : Word) (u : ℕ) :
    ∑ i ∈ range 31, rot u z i = ∑ i ∈ range 31, z i := by
  apply sum_bij' (fun i _ => (i+u)%31) (fun j _ => (j+31-u%31)%31)
  · intro i _
    exact mem_range.mpr (by omega)
  · intro i _
    exact mem_range.mpr (by omega)
  · intro i hi
    have := mem_range.mp hi
    omega
  · intro i hi
    have := mem_range.mp hi
    omega
  · intro i _
    rfl

theorem Low.step {z : Word} (h : Low z) : Low (rot 30 z) := by
  intro t ht
  have eq := once_sum (fun i => (i.choose t:ℤ)) z
  change (31:ℤ) ∣ ∑ i ∈ range 31, (i.choose t:ℤ)*rot 30 z i
  cases t with
  | zero =>
    simp only [Nat.choose_zero_right,Nat.cast_one,sub_self,zero_mul,add_zero] at eq
    rw [show (∑ i ∈ range 31, (i.choose 0:ℤ)*rot 30 z i) = ∑ i ∈ range 31, (1:ℤ)*rot 30 z i by simp,eq]
    simpa [Block14.moment] using h 0 (by decide)
  | succ a =>
    have hd : (31:ℤ) ∣ (Nat.choose 31 (a+1):ℤ) :=
      Int.ofNat_dvd.mpr (by
        have hx := Rays.one_factor (by decide : Nat.Prime 31) (m:=1)
          ⟨0,rfl⟩ (i:=a+1) (by omega) (by omega)
        exact hx)
    rw [Nat.choose_eq_zero_of_lt (by omega : 0 < a+1),Nat.cast_zero,sub_zero] at eq
    have hh := dvd_add (h a (by omega)) (h (a+1) ht)
    apply (dvd_add_left (dvd_mul_of_dvd_left hd (z 30))).mp
    rw [eq]
    simp only [Nat.choose_succ_succ, Nat.cast_add,add_mul,sum_add_distrib]
    exact hh

theorem Low.rotate {z : Word} (h : Low z) (u : ℕ) (hu : u ≤ 31) : Low (rot u z) := by
  suffices hh : ∀ v ≤ 31, Low (rot (31-v) z) from by simpa [Nat.sub_sub_self hu] using hh (31-u) (by omega)
  intro v hv
  induction v with
  | zero =>
    intro t ht
    have he (i : ℕ) (hi : i ∈ range 31) : rot (31-0) z i = z i := by
      have := mem_range.mp hi
      rw [rot,show (i+(31-0))%31 = i by omega]
    unfold Block14.moment
    rw [sum_congr rfl (fun i hi => congrArg ((i.choose t:ℤ)*·) (he i hi))]
    exact h t ht
  | succ v ih =>
    have eq : rot (31-(v+1)) z = rot 30 (rot (31-v) z) := by
      funext i
      unfold rot
      congr 1
      omega
    rw [eq]
    exact (ih (by omega)).step

end Shortest
