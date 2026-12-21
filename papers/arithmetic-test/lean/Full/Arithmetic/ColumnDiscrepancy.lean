import Arithmetic.TriangularMoments
import Arithmetic.AddedFrequencies

/-! All prescribed discrepancies at once. The retained columns
already match, the added ones are controlled by (28), and the last
ordinary moment by (31). -/
namespace Arithmetic.Legendre
open Polynomial Finset Filter
open scoped ComplexConjugate Classical
noncomputable section

variable {m n k d h : ℕ} {a s E : ℝ} {w : ℕ → ℝ} {D G : ℤ[X]} {P : ℝ[X]} {r : Bool}

theorem col_at_one (P : ℝ[X]) (n h : ℕ) :
    colSum n h (P.map rC).coeff 1 = (moment n h P:ℂ) := by
  simp only [colSum,moment,Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_mul,
    Complex.ofReal_natCast,coeff_map,column,point,add_zero,one_pow,one_mul]
  rfl

theorem col_constant (hP : P.natDegree < n) (z : ℂ) :
    colSum n 0 (P.map rC).coeff z = eval z (P.map rC) / n := by
  rw [col_leading (by intro i hi; omega),word_of_coeff (by omega)
    (natDegree_map_le.trans (by omega)),pair_zero,L_coeff]
  simp [normFactor]

theorem col_vanish (hP : P.natDegree < n) {z : ℂ} (hz : z ≠ 0)
    (he : (X-C z)^(h+1) ∣ P.map rC) :
    colSum n h (P.map rC).coeff z = 0 := by
  apply col_zero
  intro i hi
  rw [word_of_coeff (by omega) (natDegree_map_le.trans (by omega))]
  exact (pair_dvd hz _ _).mp he i (Nat.lt_succ_of_le hi)

theorem discrepancy_bound (hs : Roster m k (retained m k a)) (hn : 0 < n)
    (hP : P.natDegree < n)
    (hp : (pad m k (retained m k a)).map toReal ∣ P)
    (he : ∀ d ∈ extra m k \ retained m k a, ∀ z, IsPrimitiveRoot z d →
      ‖eval z (P.map rC)‖ ≤ E)
    (h1 : |moment n k P| ≤ E/n) (i : Index m k) :
    ‖measure n 0 (P.map rC).coeff i‖ ≤ E/n := by
  have he' : (Grid.product m k k (retained m k a)).map toC ∣ P.map rC := by
    rw [Grid.product_base hs,← rC_toReal]
    exact Polynomial.map_dvd _ hp
  have hz := primitive i
  have hd := index_pos i
  have h0 := (abs_nonneg _).trans h1
  change ‖colSum n (level i) (P.map rC).coeff (root i)‖ ≤ _
  by_cases hv : i.1.val ∈ insert 1 (retained m k a) ∧ level i < Grid.depth m k k i.1.val
  · have hf : cyclotomic i.1.val ℂ ^ Grid.depth m k k i.1.val ∣ P.map rC := by
      rw [Grid.product,Polynomial.map_prod] at he'
      simpa only [Polynomial.map_pow,map_cyclotomic] using
        ((dvd_prod_of_mem _ hv.1).trans he')
    have hu : (X-C (root i))^(level i + 1) ∣ P.map rC :=
      (pow_dvd_pow _ hv.2).trans
        ((pow_dvd_pow_of_dvd (dvd_iff_isRoot.mpr (hz.isRoot_cyclotomic hd)) _).trans hf)
    rwa [col_vanish hP (hz.ne_zero hd.ne') hu,norm_zero]
  have hi : level i < Grid.depth m k (k+1) i.1.val := i.2.1.isLt
  by_cases ho : i.1.val = 1
  · have hh : level i = k := by
      simp only [ho,Grid.depth,if_true,mem_insert_self,true_and] at hv hi
      omega
    rw [ho] at hz
    have hu : root i = 1 := by simpa using hz.pow_eq_one
    rwa [hh,hu,col_at_one,Complex.norm_real,Real.norm_eq_abs]
  have hi' : i.1.val ∈ extra m k \ retained m k a := by
    refine mem_sdiff.mpr ⟨(mem_insert.mp i.1.property).resolve_left ho,fun h => ?_⟩
    apply hv
    exact ⟨mem_insert_of_mem h,by simpa only [Grid.depth,if_neg ho] using hi⟩
  have hz0 : level i = 0 := by rw [Grid.new_depth hs hi'] at hi; omega
  rw [hz0,col_constant hP,norm_div,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (he _ hi' _ hz) (by positivity)

end
end Arithmetic.Legendre
