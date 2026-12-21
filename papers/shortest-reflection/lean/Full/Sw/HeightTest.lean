import Sw.HeightCycle

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Rays
variable {p m k a b j d s ρ : ℕ} {F G : ℤ[X]} {u z : Word}

theorem body_eq (hp : 0 < p) (hm : 0 < m) :
    X^m-1 ∣ poly (p*m) u ↔ ∀ j < m, ∑ i ∈ range p, u (m*i+j) = 0 := by
  rw [cycle_iff hm]
  refine forall_congr' fun j => forall_congr' fun hj => ?_
  rw [←partition_slots hm _ hj p hp]
  have h : ∑ i ∈ range p, slot (p*m) (m*i+j) (poly (p*m) u) =
      ∑ i ∈ range p, u (m*i+j) := by
    refine sum_congr rfl fun i hi => direct_slot u ?_
    have g := Nat.mul_le_mul_left m (show i+1 ≤ p from mem_range.mp hi)
    rw [Nat.mul_succ,mul_comm m p] at g
    omega
  rw [h]

theorem whole_poly (e : ∀ i < k, u i = (p:ℤ)^a*z i) :
    poly k u = C ((p:ℤ)^a)*poly k z := by
  unfold poly Obstruction.polynomial
  rw [mul_sum]
  exact sum_congr rfl fun _ h => by rw [e _ (mem_range.mp h),map_mul,mul_assoc]

theorem height_test (hp : Nat.Prime p) (e : m=p^j) (hs : 0 < s) (hsp : s < p) (hr : ρ < m)
    (a : ℕ) (u : Word) (balance : ∀ j < m, ∑ i ∈ range p, u (m*i+j)=0) :
    LocalDiv (p*m) ((X-1)^(m*s+ρ+a*((p-1)*m))) (poly (p*m) u) ↔
      ∃ z, Input p m s ρ z ∧ ∀ i < p*m, u i = (p:ℤ)^a * z i := by
  constructor
  · intro w
    have pm : 0 < m := by rw [e]; exact pow_pos hp.pos _
    obtain ⟨z,t,g⟩ := local_profile hp e hs hsp hr ((body_eq hp.pos pm).mpr balance) w
    exact ⟨z,t,fun i hi => (direct_slot _ hi).symm.trans (g i hi)⟩
  rintro ⟨z,t,g⟩
  rw [whole_poly g]
  exact rebuild_local hp e hs hsp hr t a

theorem residue_ring {ζ : ℂ} (hd : 0 < d) (e : IsPrimitiveRoot ζ d) :
    LocalDiv d ((X-1)^k) F ↔
      ∃ y ∈ Algebra.adjoin ℤ ({ζ}:Set ℂ), aeval ζ F = (1-ζ)^k*y := by
  rw [Algebra.adjoin_singleton_eq_range_aeval]
  have h : ∀ T : ℤ[X], phi d ∣ F-(X-1)^k*T ↔
      aeval ζ F = (ζ-1)^k*aeval ζ T := by
    intro T
    rw [point hd e,map_sub,sub_eq_zero,map_mul,map_pow,map_sub,aeval_X,map_one]
  constructor
  · rintro ⟨T,a⟩
    refine ⟨_,⟨(-1:ℤ[X])^k*T,rfl⟩,?_⟩
    rw [(h T).mp a,map_mul,map_pow,map_neg,map_one,←mul_assoc,←mul_pow]
    ring!
  rintro ⟨_,⟨T,rfl⟩,b⟩
  refine ⟨(-1:ℤ[X])^k*T,(h _).mpr ?_⟩
  rw [b,map_mul,map_pow,map_neg,map_one,←mul_assoc,←mul_pow]
  ring!

end
end Shortest.Frequency
