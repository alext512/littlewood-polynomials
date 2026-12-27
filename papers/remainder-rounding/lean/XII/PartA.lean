import XII.AllPairs
import XII.Six

/-! Theorem 1, with the exact finite guards and all three counting conventions. -/
namespace XII
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

/-- The arithmetic and interval assertions of Theorem 1 at a fixed pair. -/
structure TheoremOne (n k : ℕ) : Prop where
  explicitF : modulus n k = layers (384*k) (Compute.count n k)
  monic : (modulus n k).Monic
  degree : (modulus n k).natDegree ≤ (384*k)^2
  roots : ∀ {z : ℂ}, ((modulus n k).map toC).IsRoot z →
    ∃ d ∈ Icc 1 (384*k), 0 < copies n k d ∧ IsPrimitiveRoot z d
  margin : (Compute.margin n k:ℝ) = slack n k
  guards : Compute.check n k = true ↔ Guards n k
  necessity : ∀ {r : Bool} {G : ℤ[X]}, Littlewood n G → (X-1)^k ∣ G →
    Meets r n k G.coeff → Test n k r 1
  moments : ∀ {H W c}, Common n k H W c → (X-1)^k ∣ W
  average_real : ∀ {H W c}, Common n k H W c → Mirror n k H.coeff →
    Common n k H (average n k W) c ∧
      F167.reflects n (((-1:ℤ)^k:ℤ):ℝ) (average n k W).coeff
  inward : Guards n k → ∀ {H W}, Common n k H W (1-slack n k) →
    Count n k H (fun _ => True) ∧ Count n k H (Neither n) ∧
      (Mirror n k H.coeff → Count n k H (fun G => Mirror n k G.coeff))
  implementation : Guards n k → ∀ {r c}, c ≤ 1 →
    (Test n k r c ↔ ∃ R : ℤ[X], R.natDegree < (modulus n k).natDegree ∧
      Size (digitBound n k) R ∧ arithmeticTest n k r R ∧ RealImage n k c R)
  space : Guards n k →
    let b : ℝ := 2048*(16*(k:ℝ)^2)*Real.log n
    (bitsAllocated n k : ℝ) ≤
      128*(16*(k:ℝ)^2+1)^2 * (b+1) * (5*b+9)

theorem partA {n k : ℕ} (hk : 0 < k) (hn : k < n) : TheoremOne n k :=
  ⟨raw_formula hk hn,raw_monic hk hn,raw_bound hk hn,raw_root hk hn,Compute.margin_eq hk hn,
    Compute.check_iff _ _,outer,fun h => h.lower_all hk hn,fun h => h.symmetrize_all hk hn,
    fun h => finite_inner h,fun h => bounded_test h,Guards.space⟩

/-- The exponent is absolute, and the length threshold may depend on the
window constant. In particular k is not required to tend to infinity. -/
theorem theorem_one :
    (∀ n k : ℕ, 0 < k → k < n → TheoremOne n k) ∧
    (∃ e : ℕ, ∀ C : ℝ, 0 < C → ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 0 < k → Even n →
      InWindow C n k → Guards n k ∧ slack n k ≤ (2*(k:ℝ))^e * (Real.log n)^3 / n) ∧
    (∀ᶠ n : ℕ in atTop, ∀ (k : ℕ) (H : ℤ[X]), 0 < k → Littlewood n H →
      (X-1)^k ∣ H → InWindow 4 n k) := by
  obtain ⟨A,hA⟩ := cheb_exists
  exact ⟨fun _ _ => partA,⟨allowancePower A,fun _ hc => uniform_guards hc hA⟩,possible_orders⟩

end
end XII
