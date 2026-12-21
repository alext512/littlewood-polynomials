import Sw.PoleSieve

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Poles
open Symmetry Spectrum

variable {L n k q d e p i j b t G D h : ℕ} {u v a : Seq ℂ}
  {m μ : ℕ → ℕ} {s : Finset ℕ} {z w : ℂ} {P Q : ℂ[X]} {A B F T : ℤ[X]} {H : ℝ}

variable {c r : Family}

theorem top_matches (t : Neighbor.Grid L k q n G a μ)
    (hd : d ∈ orders L) (live : base k q d < μ d)
    (prim : IsPrimitiveRoot z d) (same : act (fieldP (orders L) (base k q)) (a-u) = 0)
    (eq : expansion (orders L) μ c = u) :
    let b := μ d-1
    leading d b ((orders L).erase d) μ a z = b.factorial*c d z b ∧ c d z b ≠ 0 := by
  intro b
  let s := (orders L).erase d
  let F := fieldP s μ
  have good : ∀ i ∈ orders L, 0 < i := fun i hi => (orders_mem.mp hi).1
  have pd := good d hd
  obtain ⟨B,hB⟩ := paper_22_76 t hd live same
  obtain ⟨_,e,w,h⟩ := hB z prim
  have ht : aeval jump (deleted d b F z) u 0 =
      z^b * (b.factorial * c d z b) * slope d z ^ μ d * aeval z F :=
    extract_top hd good prim (Nat.zero_lt_of_lt live) eq
  have comp : z^b * leading d b s μ a z * slope d z ^ μ d * aeval z F =
      z^b * (b.factorial * c d z b) * slope d z ^ μ d * aeval z F := by
    refine Eq.trans ?_ (e.symm.trans ht)
    rw [h]
    simp only [b,s,F,fieldP,map_prod,map_pow]
  constructor
  · have nz : aeval z F ≠ 0 := outside pd prim
      (s:=s) (fun _ hi => ⟨good _ (mem_erase.mp hi).2,(mem_erase.mp hi).1⟩) μ
    exact mul_left_cancel₀ (pow_ne_zero b (prim.ne_zero pd.ne'))
      (mul_right_cancel₀ (pow_ne_zero (μ d) (slope_live pd prim)) (mul_right_cancel₀ nz comp))
  intro hz
  rw [hz,mul_zero,mul_zero,zero_mul,zero_mul] at ht
  exact w (e.symm.trans ht)

end Poles

end
end Shortest.Frequency
