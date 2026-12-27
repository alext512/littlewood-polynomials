import XII.Heights

/-! Repeated squaring with an accompanying geometric sum. Every stored pair has a certified height. -/
namespace XII
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

variable {n k i j d m : ℕ} {P : ℤ[X]}

abbrev Registers := ℤ[X] × ℤ[X]

def registers (P : ℤ[X]) (j : ℕ) : Registers := (X^j %ₘ P, ones ℤ j %ₘ P)

def concatenate (P : ℤ[X]) (a b : Registers) : Registers :=
  (a.1*b.1 %ₘ P, (a.2 + a.1*b.2) %ₘ P)

def powerSum (P : ℤ[X]) : ℕ → ℕ → Registers
  | 0, _ => registers P 0
  | b+1, j =>
    let u := powerSum P b (j/2)
    let v := concatenate P u u
    if j%2 = 0 then v else concatenate P v (registers P 1)

theorem reduce_diff (hp : P.Monic) (A : ℤ[X]) : P ∣ A %ₘ P - A := by
  rw [modByMonic_eq_sub_mul_div _ hp,sub_right_comm,sub_self,zero_sub]
  exact dvd_neg.mpr (dvd_mul_right _ _)

theorem reduce_mul (hp : P.Monic) (A B : ℤ[X]) :
    P ∣ (A %ₘ P)*(B %ₘ P) - A*B := by
  have ha := dvd_mul_of_dvd_left (reduce_diff hp A) (B %ₘ P)
  have hb := dvd_mul_of_dvd_right (reduce_diff hp B) A
  convert dvd_add ha hb using 1
  ring

theorem ones_add (i j : ℕ) : ones ℤ (i+j) = ones ℤ i + X^i*ones ℤ j := by
  simp only [ones,sum_range_add,pow_add,mul_sum]

theorem append_spec (hp : P.Monic) (i j : ℕ) :
    concatenate P (registers P i) (registers P j) = registers P (i+j) := by
  simp only [concatenate,registers,pow_add,ones_add]
  congr 1
  · exact coeff_mod_congr hp (reduce_mul hp _ _)
  apply coeff_mod_congr hp
  rw [add_sub_add_comm]
  exact dvd_add (reduce_diff hp _) (reduce_mul hp _ _)

theorem power_sum_spec (hp : P.Monic) (b : ℕ) (hj : j < 2^b) :
    powerSum P b j = registers P j := by
  induction b generalizing j with
  | zero =>
    rw [pow_zero] at hj
    rw [powerSum,show j = 0 by omega]
  | succ b ih =>
    rw [pow_succ] at hj
    have hh := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr hj
    simp only [powerSum,ih hh,append_spec hp]
    split <;> congr 1 <;> omega

theorem binary_power (hp : P.Monic) (hj : j ≤ n) :
    powerSum P (Nat.clog 2 (n+1)) j = registers P j :=
  power_sum_spec hp _ (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le hj)
    (Nat.le_pow_clog (by decide) _))

theorem Range.register_size (h : Range n k) (hj : j ≤ n) :
    Size (digitBound n k) (registers (modulus n k) j).1 ∧
    Size (digitBound n k) (registers (modulus n k) j).2 := by
  constructor
  · intro i
    exact (h.coord_size hj i).trans (by
      exact_mod_cast (Nat.le_mul_of_pos_left (capCol n k) h.npos))
  intro i
  simp only [registers,← word_const,coeff_mod_word,one_mul]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc _
      ≤ ∑ _t ∈ range j, (capCol n k:ℤ) := sum_le_sum fun t ht =>
        h.coord_size ((mem_range.mp ht).le.trans hj) _
    _ = (j:ℤ)*capCol n k := by simp
    _ ≤ _ := by exact_mod_cast Nat.mul_le_mul_right (capCol n k) hj

theorem Range.live_registers (h : Range n k) (hj : j ≤ n) (hb : j < 2^(m+1)) :
    let u := powerSum (modulus n k) m (j/2)
    let v := concatenate (modulus n k) u u
    ∀ x ∈ ({u,v,registers (modulus n k) 1,powerSum (modulus n k) (m+1) j} : Finset Registers),
      Size (digitBound n k) x.1 ∧ Size (digitBound n k) x.2 := by
  have hu : j/2 < 2^m := by rwa [Nat.div_lt_iff_lt_mul (by decide),← pow_succ]
  simp only [power_sum_spec h.monic m hu,power_sum_spec h.monic _ hb,
    append_spec h.monic,mem_insert,mem_singleton]
  rintro x (rfl|rfl|rfl|rfl) <;> exact h.register_size (by have := h.npos; omega)

end
end XII
