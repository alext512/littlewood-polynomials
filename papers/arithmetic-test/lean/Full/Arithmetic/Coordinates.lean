import Arithmetic.SieveRead

/-! Each contribution to the separating row is a linear combination
of the original power coordinates. A reduced list here can omit a
positive multiplicity at a dividing prime. The order polynomial itself
is never reduced. -/
namespace Arithmetic
open Polynomial Finset
open scoped Classical
noncomputable section

def nodeLinear (n : ℕ) (Q : ℂ[X]) := Q.comp (C (n:ℂ)⁻¹ * (X+1))

def pairing (n : ℕ) (u : ℕ → ℝ) (Q : Amplitudes) (z : ℂ) : ℂ :=
  ∑ j ∈ range n, (u j:ℂ) * (z^j * eval (Margin.node n j : ℂ) (Q z))

def moment (n : ℕ) (u : ℕ → ℝ) (z : ℂ) (r : ℕ) : ℂ :=
  ∑ j ∈ range n, (u j:ℂ) * z^j * (j:ℂ)^r

variable {m k n b : ℕ} {s t : Finset ℕ} {z : ℂ} {Q : Amplitudes}
    {u w : ℕ → ℝ} {G : ℤ[X]}

theorem nodeLinear_eval (n j : ℕ) (Q : ℂ[X]) :
    eval (j:ℂ) (nodeLinear n Q) = eval (Margin.node n j:ℂ) Q := by
  rw [nodeLinear,eval_comp,eval_mul,eval_C,eval_add,eval_X,eval_one,Margin.node,
    Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_one,
    Complex.ofReal_natCast,div_eq_inv_mul]

theorem nodeLinear_bound (n : ℕ) (Q : ℂ[X]) :
    (nodeLinear n Q).natDegree ≤ Q.natDegree := by
  rw [nodeLinear,natDegree_comp]
  exact mul_le_of_le_one_right (Nat.zero_le _) (natDegree_mul_le.trans (by
    simp only [natDegree_C,zero_add]; exact (natDegree_add_le _ _).trans (by simp)))

theorem functional_expand (s : Finset ℕ) (Q : Amplitudes) (n : ℕ) (u : ℕ → ℝ) :
    functional s Q n u = ∑ z ∈ nodes s, (pairing n u Q z).re := by
  unfold pairing functional sample signal
  simp only [Complex.re_sum,Complex.re_ofReal_mul,mul_sum]
  rw [sum_comm]

theorem pairing_expand (n : ℕ) (u : ℕ → ℝ) (Q : Amplitudes) (z : ℂ) :
    pairing n u Q z = ∑ r ∈ range ((nodeLinear n (Q z)).natDegree+1),
      (nodeLinear n (Q z)).coeff r * moment n u z r := by
  simp only [pairing,← nodeLinear_eval,eval_eq_sum_range (p := nodeLinear n (Q z)),moment,mul_sum]
  rw [sum_comm (s := range n)]
  exact sum_congr rfl fun r _ => sum_congr rfl fun j _ => by ring

theorem pairing_constant (hb : (Q z).natDegree ≤ 0) :
    pairing n u Q z = eval 0 (Q z) * moment n u z 0 := by
  rw [pairing,eq_C_of_natDegree_le_zero hb,moment,mul_sum]
  exact sum_congr rfl fun j _ => by rw [eval_C,eval_C,pow_zero]; ring

theorem pairing_congr (hb : (Q z).natDegree ≤ b)
    (hu : ∀ r ≤ b, moment n u z r = moment n w z r) :
    pairing n u Q z = pairing n w Q z := by
  rw [pairing_expand,pairing_expand]
  exact sum_congr rfl fun i hi => by
    rw [hu i ((Nat.le_of_lt_succ (mem_range.mp hi)).trans ((nodeLinear_bound _ _).trans hb))]

theorem pairing_zero (hb : (Q z).natDegree ≤ b)
    (hu : ∀ r ≤ b, moment n u z r = 0) : pairing n u Q z = 0 := by
  rw [pairing_expand]
  exact sum_eq_zero fun i hi => by
    rw [hu i ((Nat.le_of_lt_succ (mem_range.mp hi)).trans ((nodeLinear_bound _ _).trans hb)),mul_zero]

theorem Roster.retained_factor (hs : Roster m k s) (ht : t ⊆ s) (hz : z ∈ nodes t) :
    cyclotomic (orderOf z) ℤ ^ (nodeCap m k (orderOf z)+1) ∣ pad m k t := by
  rw [pad,hs.order]
  rcases mem_insert.mp (node_root hz).1 with hd|hd
  · have := hs.pos
    rw [hd,nodeCap,if_pos rfl,cyclotomic_one,Nat.sub_add_cancel this]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  · rw [nodeCap,if_neg (hs.primePow (ht hd)).ne_one,pow_succ]
    exact mul_dvd_mul (dvd_mul_of_dvd_right
      (dvd_prod_of_mem (fun d => cyclotomic d ℤ ^ mult m k d) (ht hd)) _) (dvd_prod_of_mem _ hd)

theorem Roster.moment (hs : Roster m k s) (ht : t ⊆ s)
    (hu : Realizes n (orderPoly m k) (listPoly t) G u) (hz : z ∈ nodes t) :
    ∀ r ≤ nodeCap m k (orderOf z),
      Arithmetic.moment n u z r = pair ((orderPoly m k*G).map toC) z r := by
  have he := Polynomial.map_dvd rC hu
  rw [Polynomial.map_sub,rC_toReal,rC_toReal] at he
  have hd := Polynomial.map_dvd toC (hs.retained_factor ht hz)
  rw [Polynomial.map_pow,map_cyclotomic] at hd
  intro r hr
  have ha := (cycloC_pair (node_root hz).2.1 _ _).mp (hd.trans he)
    z (node_root hz).2.2 r (Nat.lt_succ_of_le hr)
  rwa [pair_sub,sub_eq_zero,pair_realWord] at ha

theorem Scaled.equal (hq : Scaled m k s Q) (hs : Roster m k s) (ht : t ⊆ s)
    (hu : Realizes n (orderPoly m k) (listPoly t) G u)
    (hw : Realizes n (orderPoly m k) (listPoly s) G w) :
    functional t Q n u = functional t Q n w := by
  rw [functional_expand,functional_expand]
  apply sum_congr rfl
  intro z hz
  have he := nodes_mono ht hz
  exact congrArg Complex.re (pairing_congr (hq.degree z he) (fun i hi =>
    (hs.moment ht hu hz i hi).trans (hs.moment (Subset.refl _) hw he i hi).symm))

end
end Arithmetic
