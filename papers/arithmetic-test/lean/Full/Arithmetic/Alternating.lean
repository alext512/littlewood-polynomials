import Arithmetic.CoarseParity
import Arithmetic.Classes

/-! Negative reflection at twelve and the value prescribed at minus
one. The residue class of -1 gives the positive alternating sum 8. -/
namespace Arithmetic.Examples
open Polynomial Finset
noncomputable section

def alt (n : ℕ) (w : ℕ → ℝ) : ℝ := ∑ j ∈ range n, w j * (-1:ℝ)^j

theorem plus_one_iff {R : Type} [CommRing R] (P : R[X]) :
    X+1 ∣ P ↔ P.eval (-1) = 0 := by
  simpa only [map_neg,C_1,sub_neg_eq_add,IsRoot.def] using (dvd_iff_isRoot (a := (-1:R)) (p := P))

theorem mirror_twelve (G : ℤ[X]) :
    ClassMirror (X+1) G (12-1-((X-1:ℤ[X])^3).natDegree) := by
  have he : (X-1:ℤ[X]).natDegree = 1 := by simpa using natDegree_X_sub_C (1:ℤ)
  have hc : X+1 ∣ G - C (G.eval (-1)) := by rw [plus_one_iff]; simp
  rw [natDegree_pow,he]
  rw [← V_twelve] at hc ⊢
  apply (classMirror_congr (s := retained 3 3 (7/8)) (fun _ hd => (powers_primePow hd).pos) hc).mpr
  rw [V_twelve,ClassMirror,plus_one_iff,reverse_C,natDegree_C]
  norm_num

theorem admissible_twelve (r : Bool) (G : ℤ[X]) :
    Admissible 12 r ((X-1)^3) (X+1) G ↔ Odd (G.eval (-1)) := by
  rw [Admissible,parity_twelve]
  exact and_iff_left (fun _ => mirror_twelve G)

theorem prescribed (G : ℤ[X]) :
    (((X-1)^3*G).map toReal).eval (-1) = -8 * ((G.eval (-1):ℤ):ℝ) := by
  rw [Polynomial.map_mul,eval_mul,Polynomial.map_pow,Polynomial.map_sub,map_X,
    Polynomial.map_one,eval_pow,eval_sub,eval_X,eval_one]
  have he : (G.map toReal).eval (-1) = ((G.eval (-1):ℤ):ℝ) := by
    have := eval₂_at_apply (p := G) toReal (-1)
    rw [← eval_map,map_neg,map_one] at this
    exact this
  rw [he]
  norm_num

theorem realizes_alt (G : ℤ[X]) (n : ℕ) (w : ℕ → ℝ) :
    Realizes n ((X-1)^3) (X+1) G w ↔
      (X-1)^3 ∣ wordPoly ℝ n w ∧ alt n w = -8 * ((G.eval (-1):ℤ):ℝ) := by
  let F := wordPoly ℝ n w
  let B := (((X-1)^3*G).map toReal)
  have hp : (X-1)^3 ∣ B := by
    unfold B
    rw [Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,map_X,Polynomial.map_one]
    exact dvd_mul_right _ _
  have hx : IsCoprime ((X-1:ℝ[X])^3) (X+1) := by
    have h : IsUnit ((1:ℝ) - (-1)) := isUnit_iff_ne_zero.mpr (by norm_num)
    simpa using (isCoprime_X_sub_C_of_isUnit_sub h).pow_left (m := 3)
  have he : X+1 ∣ F-B ↔ alt n w = -8*((G.eval (-1):ℤ):ℝ) := by
    rw [plus_one_iff,eval_sub,sub_eq_zero,prescribed]
    simp only [F,wordPoly,eval_finset_sum,eval_mul,eval_C,eval_pow,eval_X,alt]
  unfold Realizes
  rw [Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,map_X,Polynomial.map_one,
    Polynomial.map_add,map_X,Polynomial.map_one,← he]
  constructor
  · intro h
    refine ⟨?_,(dvd_mul_left _ _).trans h⟩
    simpa only [B,sub_add_cancel] using dvd_add ((dvd_mul_right _ _).trans h) hp
  · exact fun h => hx.mul_dvd (dvd_sub h.1 hp) h.2

theorem minimum_prescribed {G : ℤ[X]} {r : Bool}
    (h : Admissible 12 r ((X-1)^3) (X+1) G) :
    8 ≤ |(((X-1)^3*G).map toReal).eval (-1)| := by
  have ho := (admissible_twelve _ _).mp h
  have hn : G.eval (-1) ≠ 0 := by rw [Int.odd_iff] at ho; omega
  have he : 1 ≤ |((G.eval (-1):ℤ):ℝ)| := by exact_mod_cast Int.one_le_abs hn
  rw [prescribed,abs_mul,abs_neg,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 8)]
  linarith

theorem minimum_attained (r : Bool) :
    Admissible 12 r ((X-1)^3) (X+1) (-1) ∧
      (((X-1:ℤ[X])^3*(-1)).map toReal).eval (-1) = 8 := by
  rw [admissible_twelve,prescribed,Int.odd_iff]
  norm_num

end
end Arithmetic.Examples
