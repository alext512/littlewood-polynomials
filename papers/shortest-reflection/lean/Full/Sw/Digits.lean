import Sw.Read

/-! Block sums and residual congruences, including the final incomplete row. -/
namespace Shortest
open Polynomial Finset Rays

variable {p m k a s ρ : ℕ} {F : ℤ[X]}

theorem partition_slots (hm : 0 < m) (F : ℤ[X]) {j : ℕ} (hj : j < m) (p : ℕ) (hp : 0 < p) :
    ∑ i ∈ range p, slot (p*m) (m*i+j) F = slot m j F := by
  let R : ℤ[X] := ∑ t ∈ range (p*m), C (slot (p*m) t F)*X^t
  have hd : (X^m-1) ∣ F-R := by
    have hl : (X^m-1 : ℤ[X]) ∣ X^(p*m)-1 := ⟨_,(layer_identity p m).symm⟩
    exact hl.trans (cycle_remainder (Nat.mul_pos hp hm) F)
  have he := (cycle_iff hm).mp hd j hj
  rw [map_sub] at he
  rw [sub_eq_zero.mp he]
  simp only [R,map_sum,read_term,rectangles p m]
  have red (b : ℕ) (hb : b ∈ range m) (i : ℕ) : (m*i+b)%m = b := by
    rw [Nat.mul_add_mod,Nat.mod_eq_of_lt (mem_range.mp hb)]
  rw [sum_eq_single_of_mem j (mem_range.mpr hj)]
  · exact sum_congr rfl fun i _ => by rw [red j (mem_range.mpr hj),if_pos rfl]
  · intro b hb hne
    exact sum_eq_zero fun i _ => by rw [red _ hb,if_neg hne]

structure Profile (p m a s ρ : ℕ) (F : ℤ[X]) (z : ℕ → ℤ) : Prop where
  read : ∀ i, slot (p*m) i F = (p:ℤ)^a * z i
  balance : ∀ j < m, ∑ i ∈ range p, z (m*i+j) = 0
  low : ∀ j < m, ∀ t < s, (p:ℤ) ∣ digit p m z j t
  final : ∀ u < ρ, (p:ℤ) ∣ ∑ j ∈ range m, digit p m z j s * (j.choose u:ℤ)

theorem profile (hp : Nat.Prime p) (hm : ∃ t, m = p^t)
    (hs : 0 < s) (hsp : s < p) (hr : ρ < m)
    (hf : Level p ((p-1)*m) (m*s+ρ+a*((p-1)*m)) F) (hz : X^m-1 ∣ F) :
    ∃ z, Profile p m a s ρ F z := by
  have hm0 : 0 < m := by omega
  have hb : m ≤ m*s+ρ := le_trans (Nat.le_mul_of_pos_right _ hs) (by omega)
  have hu : m*s+ρ ≤ p*m := by
    have he := Nat.mul_le_mul_right m (show s+1 ≤ p from hsp)
    rw [Nat.succ_mul,Nat.mul_comm s m] at he
    omega
  obtain ⟨G,he,hg⟩ := residue hp hm hb hf
  let z := fun i => slot (p*m) i G
  refine ⟨z,he,?_,?_,?_⟩
  · intro j hj
    have h := partition_slots hm0 F hj p hp.pos
    simp only [he,← mul_sum,(cycle_iff hm0).mp hz j hj] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (by exact_mod_cast hp.ne_zero))
  · intro j hj t ht
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    apply inject_triangular (m:=m) (fun u => (digit p m z u t : ZMod p)) _ j hj
    intro u hu'
    have hle := Nat.mul_le_mul_left m (show t+1 ≤ s from ht)
    rw [Nat.mul_succ] at hle
    exact read_digits hp hm hu hg u t hu' (by omega)
  · intro u hu'
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simp only [Int.cast_sum,Int.cast_mul,Int.cast_natCast]
    exact read_digits hp hm hu hg u s (by omega) (by omega)

end Shortest
