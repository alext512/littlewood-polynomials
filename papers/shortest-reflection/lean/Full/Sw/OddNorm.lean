import Sw.Trace

/-! No irreducibility premise is needed. The sign product is odd
because replacing all signs by one gives product one modulo two. -/
namespace Shortest.Edge
open Polynomial Finset Rays Reflection
noncomputable section

variable {p n k : ℕ} {u : Word} {F G : ℤ[X]}

theorem even_prod {A B : ℕ → ℤ[X]} (s : Finset ℕ) (h : ∀ i ∈ s, 2 ∣ A i - B i) :
    2 ∣ (∏ i ∈ s, A i) - ∏ i ∈ s, B i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ne ih =>
    rw [prod_insert ne,prod_insert ne]
    let r := ∏ i ∈ s, A i
    let t := ∏ i ∈ s, B i
    have d : 2 ∣ r-t := ih (fun i hi => h i (mem_insert_of_mem hi))
    rw [show A a*r - B a*t = (A a-B a)*r + B a*(r-t) by ring]
    exact dvd_add (dvd_mul_of_dvd_left (h a (mem_insert_self _ _)) _) (dvd_mul_of_dvd_right d _)

theorem integer_mod (h : 2 ∣ F-G) (p : ℕ) : 2 ∣ integer p F - integer p G := by
  have e : 2 ∣ test p F - test p G := by
    apply even_prod
    intro i _
    rw [←sub_comp]
    obtain ⟨B,hB⟩ := h
    rw [hB,mul_comp,ofNat_comp]
    exact dvd_mul_right _ _
  obtain ⟨A,hA⟩ := e
  rw [integer,integer,←map_sub,←sub_mul,hA,mul_assoc,two_mul,map_add,←two_mul]
  exact dvd_mul_right _ _

theorem signs_mod (s : Signs n u) : 2 ∣ poly n u - ∑ i ∈ range n, (X:ℤ[X])^i := by
  unfold poly Obstruction.polynomial
  rw [←sum_sub_distrib]
  apply dvd_sum
  intro i hi
  rcases s i (mem_range.mp hi) with e|e
  · simp [e]
  · rw [e,map_neg,map_one,neg_mul,one_mul]
    exact ⟨-(X^i), by ring⟩

theorem nonzero (hp : Nat.Prime p) (hn : ¬ p ∣ n) (s : Signs n u) : value p (poly n u) ≠ 0 := by
  have e := geom_unit hp hn
  rw [integral hp] at e ⊢
  intro hz
  have h : integer p (poly n u) = 0 := by exact_mod_cast hz
  have g : integer p (∑ i ∈ range n, (X:ℤ[X])^i) = 1 := by exact_mod_cast e
  have := integer_mod (signs_mod s) p
  rw [g,h] at this
  omega

theorem floor_norm (hp : Nat.Prime p) (h : value p F ≠ 0) : 1 ≤ ‖value p F‖ := by
  rw [integral hp] at h ⊢
  have a : integer p F ≠ 0 := by exact_mod_cast h
  have e : 1 ≤ |integer p F| := Int.add_one_le_of_lt (abs_pos.mpr a)
  rw [Complex.norm_intCast]
  exact_mod_cast e

theorem lower (hp : Nat.Prime p) (hn : ¬ p ∣ n) (s : Signs n u) (o : Vanishes n k u) :
    (p:ℝ)^k ≤ ‖value p (poly n u)‖ := by
  obtain ⟨G,he⟩ := order_iff.mp o
  have e : poly n u = (1-X)^k * ((-1)^k * G) := by
    rw [←mul_assoc,←mul_pow,show ((1-X)*(-1):ℤ[X])=X-1 by ring,he]
  have z := nonzero hp hn s
  rw [e,times,raised,normalize hp] at z ⊢
  have nz : value p ((-1)^k * G) ≠ 0 := right_ne_zero_of_mul z
  rw [norm_mul,norm_pow,Complex.norm_natCast]
  exact le_mul_of_one_le_right (by positivity) (floor_norm hp nz)

end
end Shortest.Edge
