import XII.PartA

/-! Part B (1). The integer grid, its exact rounding convention and the unrounded order. -/
namespace XII
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

/-- The order on the right has odd prime base. Both exponents are positive. -/
structure Family (P Q : ℕ) : Prop extends Pair P Q where
  odd : Odd Q.minFac

def demand (Q r : ℕ) := (Q.totient/2)*(2*r+1)*r^2
def horizon (r : ℕ) := Nat.sqrt (r^3)
def commonMultiple (L : ℕ) := (Icc 1 L).lcm id
def extraPower (k : ℕ) := 10 * Nat.clog 2 (2*k)
def wheel (P Q : ℕ) := 2 * P.minFac * Q.minFac
def spacing (P Q r : ℕ) :=
  commonMultiple (horizon r) * wheel P Q ^ extraPower (demand Q r)
def floorLength (Q r : ℕ) := Q.minFac^(r^2)
def roundGrid (m g : ℕ) := ((m+g-1)/g)*g
def sites (P Q r : ℕ) := roundGrid (floorLength Q r) (spacing P Q r)
def tolerance (n r : ℕ) (γ : ℝ) := Real.exp (γ*r) / n
def proportion (P Q : ℕ) := rate P / rate Q

variable {P Q r n k m g d L : ℕ}

theorem Family.left_prime (h : Family P Q) : P.minFac.Prime :=
  Nat.minFac_prime h.left.ne_one

theorem Family.right_prime (h : Family P Q) : Q.minFac.Prime :=
  Nat.minFac_prime h.right.ne_one

theorem Family.three (h : Family P Q) : 2 < Q := by
  have ht := Nat.le_of_dvd h.right.pos (Nat.minFac_dvd Q)
  have := h.right_prime.two_le
  have := h.odd
  rw [Nat.odd_iff] at this
  omega

theorem Family.even_phi (h : Family P Q) : 2 ∣ Q.totient :=
  even_iff_two_dvd.mp (Nat.totient_even h.three)

theorem Family.phi_two (h : Family P Q) : 2 ≤ Q.totient :=
  Nat.le_of_dvd (Nat.totient_pos.mpr h.right.pos) h.even_phi

theorem Family.k_eq (h : Family P Q) (r : ℕ) :
    (demand Q r:ℝ) = Q.totient*((r:ℝ)+1/2)*r^2 := by
  have hh : (2:ℝ) * (↑(Q.totient/2:ℕ):ℝ) = Q.totient := by
    exact_mod_cast Nat.mul_div_cancel' h.even_phi
  unfold demand
  push_cast
  rw [← hh]
  ring

theorem Family.k_lower (h : Family P Q) (r : ℕ) : r^3 ≤ demand Q r := by
  have hu : 1 ≤ Q.totient/2 := by have := h.phi_two; omega
  rw [pow_succ',demand]
  exact Nat.mul_le_mul_right _ (le_trans (by omega : r ≤ 2*r+1)
    (Nat.le_mul_of_pos_left _ hu))

theorem Family.k_upper (h : Family P Q) (hr : 3*Q.totient ≤ r) :
    2*demand Q r ≤ r^4 := by
  have hp := h.phi_two
  rw [demand,← mul_assoc,← mul_assoc,Nat.mul_div_cancel' h.even_phi]
  calc _
      ≤ Q.totient*(3*r)*r^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    _ = 3*Q.totient*r^3 := by ring
    _ ≤ r*r^3 := Nat.mul_le_mul_right _ hr
    _ = _ := by ring

theorem horizon_spec (r : ℕ) :
    horizon r ^ 2 ≤ r^3 ∧ r^3 < (horizon r + 1)^2 :=
  ⟨Nat.sqrt_le' _,Nat.lt_succ_sqrt' _⟩

theorem horizon_floor (r : ℕ) :
    horizon r = ⌊(r:ℝ)^((3:ℝ)/2)⌋₊ := by
  rw [show (3:ℝ)/2=(↑(3:ℕ):ℝ)*(1/2) by norm_num,Real.rpow_mul (by positivity),
    Real.rpow_natCast,← Real.sqrt_eq_rpow]
  apply Eq.symm
  apply (Nat.floor_eq_iff (by positivity)).mpr
  constructor
  · rw [Real.le_sqrt (by positivity) (by positivity)]
    exact_mod_cast (horizon_spec r).1
  rw [Real.sqrt_lt (by positivity) (by positivity)]
  exact_mod_cast (horizon_spec r).2

theorem horizon_ge (r : ℕ) : r ≤ horizon r := by
  rw [horizon,Nat.le_sqrt]
  rw [← sq]
  by_cases hr : 0 < r
  · exact Nat.pow_le_pow_right hr (by decide)
  simp [Nat.eq_zero_of_not_pos hr]

theorem common_dvd (hd : d ∈ Icc 1 L) : d ∣ commonMultiple L := dvd_lcm hd

theorem common_product (L : ℕ) : commonMultiple L ∣ ∏ d ∈ Icc 1 L, d :=
  Finset.lcm_dvd fun _ hd => dvd_prod_of_mem _ hd

theorem common_pos (L : ℕ) : 0 < commonMultiple L :=
  Nat.pos_of_dvd_of_pos (common_product L) (prod_pos fun _ hd => (mem_Icc.mp hd).1)

theorem common_le (L : ℕ) : commonMultiple L ≤ L^L := by
  have hu := Nat.le_of_dvd (prod_pos fun i (hi : i ∈ Icc 1 L) => (mem_Icc.mp hi).1)
    (common_product L)
  exact hu.trans ((prod_le_prod (g:=fun _ => L) (fun d _ => Nat.zero_le d)
    (fun _ hd => (mem_Icc.mp hd).2)).trans_eq (by
    rw [prod_const,Nat.card_Icc,add_tsub_cancel_right]))

theorem wheel_pos (P Q : ℕ) : 0 < wheel P Q :=
  Nat.mul_pos (Nat.mul_pos (by decide) (Nat.minFac_pos _)) (Nat.minFac_pos _)

theorem spacing_pos (P Q r : ℕ) : 0 < spacing P Q r :=
  Nat.mul_pos (common_pos _) (pow_pos (wheel_pos _ _) _)

theorem floor_pos (Q r : ℕ) : 0 < floorLength Q r :=
  pow_pos (Nat.minFac_pos _) _

theorem roundGrid_spec (hg : 0 < g) (m : ℕ) :
    m ≤ roundGrid m g ∧ roundGrid m g < m+g ∧ g ∣ roundGrid m g ∧
    ∀ x : ℕ, m ≤ x → g ∣ x → roundGrid m g ≤ x := by
  unfold roundGrid
  have hu := Nat.mod_add_div (m+g-1) g
  have he := Nat.mod_lt (m+g-1) hg
  rw [mul_comm g] at hu
  refine ⟨by omega,by omega,dvd_mul_left _ _,?_⟩
  rintro _ hx ⟨q,rfl⟩
  rw [mul_comm g]
  apply Nat.mul_le_mul_right
  rw [Nat.div_le_iff_le_mul hg]
  rw [mul_comm g] at hx
  omega

theorem grid_spec (P Q r : ℕ) :
    floorLength Q r ≤ sites P Q r ∧ sites P Q r < floorLength Q r + spacing P Q r ∧
    spacing P Q r ∣ sites P Q r ∧
    ∀ x : ℕ, floorLength Q r ≤ x → spacing P Q r ∣ x → sites P Q r ≤ x :=
  roundGrid_spec (spacing_pos _ _ _) _

theorem sites_pos (P Q r : ℕ) : 0 < sites P Q r :=
  (floor_pos _ _).trans_le (grid_spec P Q r).1

end
end XII
