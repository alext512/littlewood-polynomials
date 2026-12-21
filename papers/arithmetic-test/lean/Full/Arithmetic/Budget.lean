import Arithmetic.ColumnSize
import Arithmetic.Sizes

namespace Arithmetic
open Finset Polynomial Filter
noncomputable section

abbrev toC : ℤ →+* ℂ := Int.castRingHom ℂ

variable {m n d k b : ℕ} {a : ℝ} {S : ℤ[X]} {s : Finset ℕ}

theorem order_unit (hm : 0 < m) (hk : k ≤ 2*block m) :
    UnitRoots ((orderPoly m k).map toC) := by
  rw [orderPoly_retained hm hk zero_lt_one le_rfl]
  simp only [Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,map_X,
    Polynomial.map_one,Polynomial.map_prod,map_cyclotomic]
  exact (unit_linear.pow _).mul (UnitRoots.prod _ _ fun _ hi =>
    (unit_cyclo (powers_primePow hi).pos).pow _)

theorem table_unit (hm : 0 < m) (hk : k ≤ 2*block m) (hs : ∀ i ∈ s, 0 < i) :
    UnitRoots ((tablePoly (orderPoly m k) (listPoly s)).map toC) := by
  simp only [tablePoly,listPoly,Polynomial.map_mul,Polynomial.map_sub,map_X,Polynomial.map_one,
    Polynomial.map_prod,map_cyclotomic]
  exact unit_linear.mul ((order_unit hm hk).mul (UnitRoots.prod _ _ fun i hi => unit_cyclo (hs i hi)))

theorem plain_degree {P V : ℤ[X]} (hp : P.Monic) (hv : V.Monic) :
    (tablePoly P V).natDegree = P.natDegree + V.natDegree + 1 := by
  have hx : (X-1 : ℤ[X]).natDegree = 1 := by simpa using natDegree_X_sub_C (1:ℤ)
  have he : (X-1 : ℤ[X]) ≠ 0 := by simpa using (monic_X_sub_C (1:ℤ)).ne_zero
  rw [tablePoly,natDegree_mul he (hp.mul hv).ne_zero,natDegree_mul hp.ne_zero hv.ne_zero,hx,add_comm]

def energyBound (m : ℕ) := (m:ℝ)^32

namespace Fourier
def modulus (n d : ℕ) := (1+2*n)^(d+1)

theorem coord_int (hs : S.Monic) (hu : UnitRoots (S.map toC))
    {j : ℕ} (hj : j ≤ n) (i : ℕ) :
    |coord S j i| ≤ (1+2*(n:ℤ))^S.natDegree := by
  have h := coord_norm (hs.map toC) hu n j hj i
  rw [coord_map hs,hs.natDegree_map,show toC (coord S j i) = ((coord S j i:ℤ) : ℂ) from rfl,
    Complex.norm_intCast] at h
  exact_mod_cast h

theorem plain_columns (hs : S.Monic) (hu : UnitRoots (S.map toC)) (n : ℕ)
    (t : Fin S.natDegree) :
    2 * ∑ j, |plain n S j t| < (modulus n S.natDegree:ℤ) := by
  have h := sum_le_card_nsmul univ (fun j => |plain n S j t|) ((1+2*(n:ℤ))^S.natDegree)
    (fun j _ => coord_int hs hu j.isLt.le t)
  simp only [card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left h (by norm_num)) ?_
  unfold modulus
  push_cast
  rw [pow_succ',← mul_assoc]
  exact mul_lt_mul_of_pos_right (by linarith) (by positivity)

theorem modulus_ge (hn : 0 < n) (d : ℕ) : 2 ≤ modulus n d := by
  have h : 2 ≤ 1 + 2*n := by omega
  exact h.trans ((pow_one (1+2*n)).symm.le.trans (Nat.pow_le_pow_right (by omega) (by omega)))

theorem modulus_cost (hm : 64 ≤ m) (hn : InBlock m n) (hd : d ≤ m^14) :
    (d:ℝ) * Real.log (modulus n d) ≤ energyBound m := by
  have he : (1:ℝ)+2*n ≤ (block (m+3):ℝ) := by
    exact_mod_cast (show 1+2*n ≤ block (m+3) by
      rw [show m+3 = ((m+1)+1)+1 by rfl,block_succ,block_succ,block_succ]
      have := hn.2
      omega)
  have hr : Real.log (1+2*(n:ℝ)) ≤ (m:ℝ)^2 := by
    apply (Real.log_le_log (by positivity) he).trans
    apply (scale_le (m+3)).trans
    push_cast
    have hm' : (64:ℝ) ≤ m := by exact_mod_cast hm
    nlinarith
  have hd' : (d:ℝ) ≤ (m:ℝ)^14 := by exact_mod_cast hd
  have hh : (d:ℝ)+1 ≤ (m:ℝ)^15 := by
    have : (64:ℝ) ≤ m := by exact_mod_cast hm
    have hh := one_le_pow₀ (n := 14) (by linarith : (1:ℝ) ≤ m)
    rw [show (m:ℝ)^15 = (m:ℝ)*(m:ℝ)^14 by ring]
    nlinarith
  rw [modulus,Nat.cast_pow,Real.log_pow]
  push_cast
  calc _
      ≤ (m:ℝ)^14 * ((m:ℝ)^15 * (m:ℝ)^2) := by
        have h0 := Real.log_nonneg (by simp : (1:ℝ) ≤ 1+2*n)
        gcongr
    _ ≤ _ := by
      unfold energyBound
      rw [← pow_add,← pow_add]
      exact pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ m by omega)) (by decide)

theorem budget_table (h : Room m) (hn : InBlock m n) (hk : k ≤ cap m) (hs : s ⊆ extra m k) :
    let S := tablePoly (orderPoly m k) (listPoly s)
    Budget n S (modulus n S.natDegree) (energyBound m) := by
  have hm := h.1
  have hb : k ≤ 2*block m := (h.order_le hk).trans (by omega)
  have hp := order_monic (by omega) hb
  have hv := list_monic s
  have he := table_unit (by omega) hb (s := s) (fun i hi => (powers_primePow (hs hi)).pos)
  refine ⟨modulus_ge hn.pos _,?_,plain_columns (table_monic hp hv) he n,?_,modulus_cost hm hn ?_⟩
  · rw [plain_degree hp hv]; omega
  · exact one_le_pow₀ (by exact_mod_cast (show 1 ≤ m by omega))
  · rw [plain_degree hp hv]
    exact total_size hm h.2.1 hk hb hs

end Fourier
end
end Arithmetic
