import Sw.FromMod
import Sw.Digits

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Rays

variable {p m k b n a s ρ d : ℕ} {z : Word}

structure Input (p m s ρ : ℕ) (z : Word) : Prop where
  balance : ∀ j < m, ∑ i ∈ range p, z (m*i+j) = 0
  low : ∀ j < m, ∀ t < s, (p:ℤ) ∣ digit p m z j t
  final : ∀ u < ρ, (p:ℤ) ∣ ∑ j ∈ range m, digit p m z j s * (j.choose u:ℤ)

theorem direct_slot (z : Word) (hi : a < d) : slot d a (poly d z) = z a := by
  simp only [poly,Obstruction.polynomial,map_sum,read_term]
  rw [sum_eq_single_of_mem a (mem_range.mpr hi)]
  · rw [Nat.mod_eq_of_lt hi,if_pos rfl]
  · intro j hj ne
    rw [Nat.mod_eq_of_lt (mem_range.mp hj),if_neg ne]

theorem Input.cycle (h : Input p m s ρ z) (hp : 0 < p) (hm : 0 < m) :
    X^m-1 ∣ poly (p*m) z := by
  rw [cycle_iff hm]
  intro j hj
  rw [← partition_slots hm _ hj p hp]
  refine Eq.trans (sum_congr rfl fun i hi => direct_slot z ?_) (h.balance j hj)
  have g := Nat.mul_le_mul_left m (show i+1 ≤ p from mem_range.mp hi)
  rw [Nat.mul_succ,mul_comm m p] at g
  omega

theorem Input.digits (h : Input p m s ρ z) (hp : Nat.Prime p) (hm : ∃ t, m=p^t)
    (lt : ρ < m) (l : b < m*s+ρ) :
    ∑ i ∈ range (p*m), (z i : ZMod p)*(i.choose b:ZMod p) = 0 := by
  have pm : 0 < m := by omega
  let t := b/m
  let a := b%m
  have e : b = m*t+a := (Nat.div_add_mod _ _).symm
  have ha : a < m := Nat.mod_lt _ pm
  have g : (∑ i ∈ range (p*m), (z i : ZMod p)*(i.choose b:ZMod p)) =
      ∑ j ∈ range m, (digit p m z j t:ZMod p)*(j.choose a:ZMod p) := by
    rw [rectangles p m]
    refine sum_congr rfl fun j hj => ?_
    rw [digit,Int.cast_sum,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [e,Int.cast_mul,Int.cast_natCast,lucas hp hm (mem_range.mp hj) ha]
    ring
  rw [g]
  have u : t ≤ s := by
    by_contra! h'
    have g' := Nat.mul_le_mul_left m h'
    rw [Nat.mul_succ] at g'
    omega
  rcases u.eq_or_lt with he|hu
  · rw [he] at e ⊢
    have q := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (h.final a (by omega))
    simpa only [Int.cast_sum,Int.cast_mul,Int.cast_natCast] using q
  exact sum_eq_zero fun j hj => by
    rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (h.low j (mem_range.mp hj) t hu),zero_mul]

theorem Input.residual (h : Input p m s ρ z) (hp : Nat.Prime p) (hm : ∃ t, m=p^t)
    (lt : ρ < m) : (X-1)^(m*s+ρ) ∣ reduce p (poly (p*m) z) := by
  let T := compRingHom (X+1 : (ZMod p)[X])
  have eC (a : ℤ) : T (reduce p (C a)) = C (a:ZMod p) := by simp [T,reduce]
  have eR : T (reduce p X) = X+1 := by simp [T,reduce]
  have v : X^(m*s+ρ) ∣ T (reduce p (poly (p*m) z)) := by
    rw [X_pow_dvd_iff]
    intro b hb
    simp only [poly,Obstruction.polynomial,map_sum,map_mul,map_pow,eR,eC,
      finset_sum_coeff,coeff_C_mul,coeff_X_add_one_pow]
    exact h.digits hp hm lt hb
  have r := map_dvd (compRingHom (X-1 : (ZMod p)[X])) v
  simpa [T,comp_assoc] using r

end
end Shortest.Frequency
