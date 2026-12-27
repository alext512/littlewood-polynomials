import XII.MixedNorm

/-! A finite lower bound in §6 from the two lower cyclotomic factors and the unit change at Q. -/
namespace XII
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

variable {P Q d a b : ℕ} {V U H G : ℤ[X]} {z : ℂ} {M : ℝ}

theorem mixed_nonzero (he : 0 < a) (hn : d ≠ a)
    (hz : IsPrimitiveRoot z d) : aeval z (cyclotomic a ℤ) ≠ 0 := by
  letI : NeZero (a:ℂ) := ⟨by exact_mod_cast he.ne'⟩
  rw [cyclo_eval]
  exact fun h => hn (hz.unique (isRoot_cyclotomic_iff.mp h))

theorem evalNorm_ub (hd : 0 < d) (h : ∀ z : ℂ, IsPrimitiveRoot z d → ‖aeval z H‖ ≤ M) :
    evalNorm d H ≤ M^d.totient := by
  rw [evalNorm,← Complex.card_primitiveRoots,← prod_const]
  exact prod_le_prod (fun _ _ => norm_nonneg _) (fun z hz => h z ((mem_primitiveRoots hd).mp hz))

theorem Pair.distance (hp : Pair P Q)
    (hd : cyclotomic Q ℤ ^ a * cyclotomic P ℤ ^ b ∣ G)
    (hg : ∀ z : ℂ, IsPrimitiveRoot z (P*Q) → aeval z G ≠ 0)
    (hV : UnitAt Q V) (U : ℤ[X])
    (he : ∀ z : ℂ, IsPrimitiveRoot z (P*Q) →
      aeval z H = aeval z (2 * G * (V + cyclotomic Q ℤ * U)))
    (hu : ∀ z : ℂ, IsPrimitiveRoot z (P*Q) → ‖aeval z H‖ ≤ M) :
    2 * Real.exp ((a:ℝ)*rate P + b*rate Q) ≤ M := by
  have hs := Nat.mul_pos hp.left.pos hp.right.pos
  let z := Complex.exp (2 * Real.pi * Complex.I / (P*Q:ℕ))
  have hz : IsPrimitiveRoot z (P*Q) := Complex.isPrimitiveRoot_exp _ hs.ne'
  have hn : aeval z H ≠ 0 := by
    rw [he z hz,_root_.map_mul,_root_.map_mul,_root_.map_ofNat]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hg _ hz)) (hp.bracket hz hV U)
  have hc : ∃ T : ℤ[X],
      aeval z (2 * (cyclotomic Q ℤ^a * cyclotomic P ℤ^b)) * aeval z T = aeval z H := by
    obtain ⟨B,hB⟩ := hd
    refine ⟨B*(V+cyclotomic Q ℤ*U),?_⟩
    rw [← _root_.map_mul,he z hz,hB]
    simp only [mul_assoc]
  obtain ⟨T,hT⟩ := hc
  have hm := (norm_nonneg _).trans (hu z hz)
  rw [← pow_le_pow_iff_left₀ (by positivity) hm (Nat.totient_pos.mpr hs).ne',hp.geom_power]
  have hx := evalNorm_le hs hz hn hT
  rw [norm_mul_poly,norm_two,norm_mul_poly,norm_pow_poly,norm_pow_poly,hp.norm_Q,hp.norm_P,
    ← mul_assoc] at hx
  exact hx.trans (evalNorm_ub hs hu)

end
end XII
