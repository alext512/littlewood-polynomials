import XII.Balanced

/-! The actual initial integral class. Frobenius on the reserved 2-power gives parity with all multiplicities. -/
namespace XII
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

variable {P Q n k L r M d a : ℕ} {m : ℕ → ℕ} {B : ℤ[X]}

def seedRows (P Q n k L d : ℕ) :=
  if initialOrder P Q L d then copies n k d else 0

def seedMod (P Q n k L : ℕ) := layers (4*k) (seedRows P Q n k L)

def seed (P Q n k L : ℕ) := ones ℤ n - ones ℤ n %ₘ seedMod P Q n k L

theorem Range.modulus_eq (h : Range n k) : modulus n k = layers (4*k) (copies n k) :=
  h.cover.finite_product

theorem Range.slots (h : Range n k) :
    ∑ d ∈ Icc 1 (4*k), copies n k d ≤ 16*k^2 := by
  refine le_trans ?_ h.degree
  rw [h.modulus_eq,layer_degree]
  exact sum_le_sum fun d hd => Nat.le_mul_of_pos_right _ (Nat.totient_pos.mpr (mem_Icc.mp hd).1)

theorem power_gap (hd : d ∣ n) :
    (X^d-1 : (ZMod 2)[X]) ∣ X^n-1 := by
  obtain ⟨j,rfl⟩ := hd
  rw [pow_mul]
  simpa only [one_pow] using sub_dvd_pow_sub_pow (X^d : (ZMod 2)[X]) 1 j

theorem repeated_gap (hd : d*2^a ∣ n) :
    (X^d-1 : (ZMod 2)[X])^(2^a) ∣ X^n-1 := by
  rw [sub_pow_char_pow,← pow_mul,one_pow]
  exact power_gap hd

theorem Balanced.seed_size (h : Balanced P Q r n k L) :
    1 + ∑ d ∈ Icc 1 (4*k), seedRows P Q n k L d ≤ 2^reserve k := by
  rw [add_comm]
  apply Nat.succ_le_of_lt
  apply lt_of_le_of_lt _ (reserve_bound h.pos)
  refine le_trans ?_ h.slots
  apply sum_le_sum
  intro d _
  unfold seedRows
  split
  · exact le_rfl
  exact Nat.zero_le _

theorem seed_power (P Q n k L : ℕ) (hM : ∀ d ∈ Icc 1 (4*k), initialOrder P Q L d → d ∣ M) :
    (seedMod P Q n k L).map modTwo ∣
      (X^M-1 : (ZMod 2)[X])^(∑ d ∈ Icc 1 (4*k), seedRows P Q n k L d) := by
  simp only [seedMod,layers,Polynomial.map_prod,Polynomial.map_pow,map_cyclotomic,
    ← prod_pow_eq_pow_sum]
  apply prod_dvd_prod_of_dvd
  intro d hd
  unfold seedRows
  split_ifs with he
  · exact pow_dvd_pow_of_dvd ((cyclotomic.dvd_X_pow_sub_one d _).trans (power_gap (hM d hd he))) _
  exact dvd_of_eq (by rw [pow_zero,pow_zero])

theorem Balanced.parity_seed (h : Balanced P Q r n k L) :
    (seedMod P Q n k L).map modTwo ∣ ones (ZMod 2) n := by
  obtain ⟨M,_,hd,he⟩ := h.grid.core
  have hh : (X-1 : (ZMod 2)[X]) ≠ 0 := by simpa using X_sub_C_ne_zero (1:ZMod 2)
  apply (mul_dvd_mul_iff_left hh).mp
  rw [ones,mul_geom_sum]
  apply dvd_trans _ (repeated_gap hd)
  apply dvd_trans _ (pow_dvd_pow _ h.seed_size)
  rw [pow_add,pow_one]
  exact mul_dvd_mul (by simpa only [pow_one] using power_gap (one_dvd M))
    (seed_power P Q n k L he)

theorem binary_dvd (h : B.map modTwo = 0) : (2:ℤ[X]) ∣ B := by
  rw [← show C (2:ℤ) = 2 by simp,C_dvd_iff_dvd_coeff]
  intro i
  have he := congrArg (fun F : (ZMod 2)[X] => F.coeff i) h
  simp only [coeff_map,coeff_zero] at he
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp he

theorem Balanced.seed_even (h : Balanced P Q r n k L) :
    (2:ℤ[X]) ∣ seed P Q n k L - ones ℤ n := by
  apply binary_dvd
  have hm : (seedMod P Q n k L).Monic := layers_monic _ _
  have he : (ones ℤ n).map modTwo = ones (ZMod 2) n := by
    simp only [ones,Polynomial.map_sum,Polynomial.map_pow,map_X]
  rw [seed,Polynomial.map_sub,Polynomial.map_sub,map_modByMonic _ hm,he,
    (modByMonic_eq_zero_iff_dvd (hm.map _)).mpr h.parity_seed,sub_zero,sub_self]

theorem seed_zero (hd : d ∈ Icc 1 (4*k)) (hi : initialOrder P Q L d) :
    cyclotomic d ℤ ^ copies n k d ∣ seed P Q n k L := by
  have hh : (seedMod P Q n k L).Monic := layers_monic _ _
  rw [seed,modByMonic_eq_sub_mul_div _ hh,sub_sub_cancel]
  apply dvd_mul_of_dvd_left
  rw [seedMod,layers,← show seedRows P Q n k L d = copies n k d from if_pos hi]
  exact dvd_prod_of_mem (fun j => cyclotomic j ℤ ^ seedRows P Q n k L j) hd

end
end XII
