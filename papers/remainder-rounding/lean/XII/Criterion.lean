import XII.Solver
import Arithmetic.Projection
import F167.Polynomials

/-! A single congruence exactly matches the analytic coordinates. Real projection preserves it. -/
namespace XII.Frame
open Finset Filter Polynomial Arithmetic
open Arithmetic.Legendre
open scoped Classical Topology ComplexConjugate
noncomputable section

variable {m : ℕ → ℕ} {S : Finset Node} {D n t d : ℕ} {z : ℂ}
  {a f : ℕ → ℂ} {τ T : ℝ} {H : ℤ[X]} {x : Box (rows D m) → ℂ}

theorem distinct (h : d ≠ t) : IsCoprime (cyclotomic d ℂ) (cyclotomic t ℂ) := by
  simpa only [coe_mapRingHom,map_cyclotomic] using
    (cyclotomic.isCoprime_rat h).map (mapRingHom (algebraMap ℚ ℂ))

theorem frequency_iff (hn : 0 < n) (hd : 0 < d) (u : ℕ → ℂ) (b : ℕ) :
    cyclotomic d ℂ ^ b ∣ wordPoly ℂ n u ↔
      ∀ z : ℂ, IsPrimitiveRoot z d → ∀ i < b, colSum n i u z = 0 := by
  rw [cyclo_complex_dvd hd]
  apply forall_congr'
  intro z
  apply forall_congr'
  intro hz
  rw [← taylor_dvd_iff,pair_dvd (hz.ne_zero hd.ne'),col_iff hn]

theorem whole_iff (hn : 0 < n) (u : ℕ → ℂ) :
    (layers D m).map toC ∣ wordPoly ℂ n u ↔ read (S:=rows D m) n u = 0 := by
  simp only [layers,Polynomial.map_prod,Polynomial.map_pow,map_cyclotomic]
  constructor
  · intro hu
    funext i
    obtain ⟨d,hd,hz,hi⟩ := rows_mem.mp i.property
    exact (frequency_iff hn (mem_Icc.mp hd).1 u _).mp ((dvd_prod_of_mem (fun j => cyclotomic j ℂ ^ m j) hd).trans hu)
      _ hz _ hi
  intro hh
  apply Finset.prod_dvd_of_coprime
  · exact fun _ _ _ _ hne => (distinct hne).pow
  intro d hd
  apply (frequency_iff hn (mem_Icc.mp hd).1 u _).mpr
  intro z hz i hi
  exact congrFun hh ⟨(z,i),rows_mem.mpr ⟨d,hd,hz,hi⟩⟩

theorem poly_sub (n : ℕ) (u v : ℕ → ℂ) :
    wordPoly ℂ n (u-v) = wordPoly ℂ n u - wordPoly ℂ n v := by
  simp only [wordPoly,Pi.sub_apply,_root_.map_sub,sub_mul,sum_sub_distrib]

def values (n : ℕ) (S : Finset Node) (H : ℤ[X]) := read (S:=S) n (H.map toC).coeff

theorem agreement_iff (hh : H.natDegree < n) (u : ℕ → ℂ) :
    (layers D m).map toC ∣ wordPoly ℂ n u - H.map toC ↔
      read n u = values n (rows D m) H := by
  have hn := (Nat.zero_le _).trans_lt hh
  have he := whole_iff (D:=D) (m:=m) hn (u-(H.map toC).coeff)
  rwa [poly_sub,F167.on_sites (natDegree_map_le.trans_lt hh),read_sub,sub_eq_zero] at he

theorem Plan.lift (hh : H.natDegree < n)
    (h : Plan n D (rows D m) (values n (rows D m) H) x a f T τ) (hs : Room n D T τ) :
    ∃ W : ℝ[X], W.natDegree < n ∧ (∀ i < n, |W.coeff i| ≤ 1-τ) ∧
      (layers D m).map toReal ∣ W - H.map toReal := by
  obtain ⟨w,hw,hb⟩ := h.solve hs
  have he := (agreement_iff (D:=D) (m:=m) hh w).mpr hw
  rw [← rC_toReal,← rC_toReal] at he
  refine ⟨_,(project_degree _).trans_lt ((word_degree _ _).trans_lt
    (by have := hs.positive; omega)),?_,project_congr he⟩
  intro i hi
  rw [project_coeff,word_coeff _ hi]
  exact (Complex.abs_re_le_norm _).trans (hb i hi)

end
end XII.Frame
