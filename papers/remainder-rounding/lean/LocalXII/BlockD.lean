import LocalXII.NormalizeE
import LocalXII.Layers
import Arithmetic.Collision

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Inner
open SignReserve Filter
open scoped Classical
variable {n k d s : ℕ} {A δ : ℝ} {H : ℤ[X]} {W : ℝ[X]} {L G : ℤ[X]}

def block (k : ℕ) := layers ((2*k)^2) (fun _ => k+1)

def length (k : ℕ) := (2*k)^20

theorem block_monic (k : ℕ) : (block k).Monic := layers_monic _ _

theorem block_units (k : ℕ) : UnitRoots ((block k).map toC) := by
  rw [block,layers,Polynomial.map_prod]
  apply UnitRoots.prod
  intro s hs
  rw [Polynomial.map_pow,map_cyclotomic]
  exact (unit_cyclo (mem_Icc.mp hs).1).pow _

theorem block_degree (hk : 0 < k) : (block k).natDegree ≤ (2*k)^5 := by
  rw [block,layer_size]
  calc
    _ ≤ ∑ _ ∈ Icc 1 ((2*k)^2), (2*k)*((2*k)^2) := by
      exact sum_le_sum fun t ht => Nat.mul_le_mul (by omega)
        ((Nat.totient_le t).trans (mem_Icc.mp ht).2)
    _ = _ := by
      rw [sum_const,Nat.card_Icc,Nat.add_sub_cancel,smul_eq_mul]
      ring

theorem length_two (hk : 0 < k) : 2 ≤ length k :=
  (show 2 ≤ 2*k by omega).trans (Nat.le_self_pow (by decide) _)

theorem block_room (hk : 0 < k) (hm : d ≤ (2*k)^5) :
    Fourier.modulus (length k) d ^ d < 2 ^ length k := by
  have two : 2 ≤ 2*k := by omega
  have live : 0 < length k := by unfold length; positivity
  have h : 1+2*length k ≤ (2^(2*k))^22 := by
    calc
      _ ≤ 4*length k := by omega
      _ ≤ (2*k)^2 * length k := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left two 2)
      _ = (2*k)^22 := by unfold length; ring
      _ ≤ _ := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
  have hx : 22*((d+1)*d) ≤ (2*k)^16 := by
    have d1 : d+1 ≤ (2*k)^6 :=
      Nat.succ_le_of_lt (hm.trans_lt (Nat.pow_lt_pow_right (by omega) (by decide)))
    calc
      _ ≤ (2*k)^5 * ((2*k)^6 * (2*k)^5) :=
        Nat.mul_le_mul (le_trans (by decide : 22 ≤ 2^5) (Nat.pow_le_pow_left two 5))
          (Nat.mul_le_mul d1 hm)
      _ = _ := by ring
  unfold Fourier.modulus
  rw [← pow_mul]
  refine (Nat.pow_le_pow_left h _).trans_lt ?_
  rw [← pow_mul,← pow_mul]
  apply Nat.pow_lt_pow_right (by decide)
  refine (Nat.mul_le_mul_left (2*k) hx).trans_lt ?_
  rw [← pow_succ']
  exact Nat.pow_lt_pow_right (by omega) (by decide)

end Inner

end
end LocalXII
