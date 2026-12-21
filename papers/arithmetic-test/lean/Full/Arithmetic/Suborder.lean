import Arithmetic.SuborderCore
import Arithmetic.GridRows
import Mathlib.Algebra.Polynomial.Expand

/-! Monotonicity on all suborders of the column system. -/
namespace Arithmetic.Grid
open Finset Polynomial
noncomputable section

variable {m k d e : ℕ} {a : ℝ}

theorem depth_mono (hs : Roster m k (retained m k a)) (ha : Allowed m a)
    (hd : d ∈ insert 1 (retained m k a)) (h : e ∣ d) :
    e ∈ insert 1 (retained m k a) ∧ depth m k (k+1) d ≤ depth m k (k+1) e := by
  by_cases he : e = 1
  · subst e
    refine ⟨mem_insert_self _ _,?_⟩
    rw [depth,depth,if_pos rfl]
    split
    · exact le_rfl
    · exact Nat.succ_le_succ (mult_le _ _ _)
  by_cases hne : e = d
  · subst e; exact ⟨hd,le_rfl⟩
  obtain h1 | h2 := mem_insert.mp hd
  · subst d; exact False.elim (he (Nat.eq_one_of_dvd_one h))
  have hg := hs.room.1
  obtain ⟨he',_,_,hh⟩ := suborder (by omega) hs.pos
    ((eps_pos (by omega : 2 ≤ m)).trans_le ha.1) h2 h he hne
  refine ⟨mem_insert_of_mem he',?_⟩
  rw [depth,depth,if_neg (hs.primePow h2).ne_one,if_neg he]
  exact Nat.succ_le_succ hh

theorem power_root (hs : Roster m k (retained m k a)) (ha : Allowed m a)
    (hd : d ∈ insert 1 (retained m k a)) {z : ℂ} (hz : IsPrimitiveRoot z d) (b : ℕ) :
    (X-C z)^depth m k (k+1) d ∣
      expand ℂ b ((product m k (k+1) (retained m k a)).map toC) := by
  let e := orderOf (z^b)
  have he : e ∣ d := by rw [hz.eq_orderOf]; exact orderOf_pow_dvd _
  obtain ⟨he',hdepth⟩ := depth_mono hs ha hd he
  have hh : X-C (z^b) ∣ cyclotomic e ℂ :=
    dvd_iff_isRoot.mpr ((IsPrimitiveRoot.orderOf (z^b)).isRoot_cyclotomic (hs.index he'))
  have hr : X-C z ∣ expand ℂ b (X-C (z^b)) := by
    rw [dvd_iff_isRoot,IsRoot]
    simp
  have hu : cyclotomic e ℂ ^ depth m k (k+1) e ∣
      (product m k (k+1) (retained m k a)).map toC := by
    simp only [product,Polynomial.map_prod,Polynomial.map_pow,map_cyclotomic]
    exact dvd_prod_of_mem _ he'
  have hv := _root_.map_dvd (expand ℂ b) hu
  rw [_root_.map_pow] at hv
  exact (pow_dvd_pow_of_dvd (hr.trans (_root_.map_dvd (expand ℂ b) hh)) _).trans
    ((pow_dvd_pow _ hdepth).trans hv)

theorem stretch (hs : Roster m k (retained m k a)) (ha : Allowed m a) (b : ℕ) :
    basePoly m k a ∣ expand ℤ b (basePoly m k a) := by
  rw [basePoly,← product_top hs,← map_dvd_map toC Int.cast_injective (product_monic _ _ _ _),
    Polynomial.map_expand]
  conv_lhs => rw [product,Polynomial.map_prod]
  simp only [Polynomial.map_pow,map_cyclotomic]
  apply prod_dvd_of_coprime
  · exact fun _ _ _ _ hne => (cycloC_coprime hne).pow
  · intro d hd
    apply (cycloC_pair (hs.index hd) _ _).mpr
    intro z hz
    exact (pair_dvd (hz.ne_zero (hs.index hd).ne') _ _).mp (power_root hs ha hd hz b)

end
end Arithmetic.Grid
