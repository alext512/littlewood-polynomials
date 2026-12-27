import XII.PartB

/-! Independent statement comparisons for Part B with the printed hypotheses, quantifiers and both exact moduli. -/
namespace XII
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

variable {P Q n k r : ℕ} {γ τ : ℝ} {D G H : ℤ[X]}

theorem printed_clog (k : ℕ) :
    2*k ≤ 2^Nat.clog 2 (2*k) ∧ ∀ j : ℕ, 2*k ≤ 2^j → Nat.clog 2 (2*k) ≤ j :=
  ⟨(Nat.le_pow_iff_clog_le (by decide : 1 < 2)).mpr le_rfl,
    fun _ => (Nat.le_pow_iff_clog_le (by decide : 1 < 2)).mp⟩

theorem printed_spacing (P Q r : ℕ) :
    spacing P Q r =
      (Icc 1 (horizon r)).lcm id *
        (2 * P.minFac * Q.minFac)^(10*Nat.clog 2 (2*demand Q r)) := rfl

theorem RealPass.spec (p : RealPass n k τ D G) :
    G.natDegree < n ∧ (∀ i < n, Odd (G.coeff i)) ∧ (X-1)^k ∣ G ∧
      ∃ V : ℝ[X], V.natDegree < n ∧ (∀ i < n, |V.coeff i| ≤ 1-τ) ∧
        V %ₘ (D.map (Int.castRingHom ℝ)) = (G %ₘ D).map (Int.castRingHom ℝ) :=
  ⟨p.grade,p.odd,p.vanishes,p.lift⟩

theorem Separation.spec (p : Separation n k Q r τ D G H) :
    RealPass n k τ D G ∧ RealPass n k τ D H ∧
    (D /ₘ (cyclotomic Q ℤ)^2 ∣ H-G) ∧
    (∀ z : ℂ, IsPrimitiveRoot z Q →
      (∀ j < r+2, aeval z (hasseDeriv j G) = 0) ∧
      (∀ j < r, aeval z (hasseDeriv j H) = 0) ∧ aeval z (hasseDeriv r H) ≠ 0) ∧
    (∃ W : ℤ[X], (W.natDegree < n ∧ ∀ i < n, W.coeff i = 1 ∨ W.coeff i = -1) ∧
      ((X-1)^k ∣ W ∧ ¬(X-1)^(k+1) ∣ W) ∧
      ((¬∀ i < n, W.coeff (n-1-i) = 1 * W.coeff i) ∧
        (¬∀ i < n, W.coeff (n-1-i) = -1 * W.coeff i)) ∧ W %ₘ D = G %ₘ D) ∧
    (∀ W : ℤ[X], (W.natDegree < n ∧ ∀ i < n, W.coeff i = 1 ∨ W.coeff i = -1) →
      W %ₘ (D /ₘ cyclotomic Q ℤ) ≠ H %ₘ (D /ₘ cyclotomic Q ℤ)) :=
  ⟨p.good,p.bad,p.unchanged,p.first,p.exact,p.impossible⟩

theorem printed_examples (hP : IsPrimePow P) (hQ : IsPrimePow Q)
    (hd : P.minFac ≠ Q.minFac) (ho : Odd Q.minFac)
    (hg : 0 < γ) (hu : γ < 2*(Real.log P.minFac / P.totient)) :
    ∀ᶠ r : ℕ in atTop, Even r →
      let n := sites P Q r
      let k := demand Q r
      let τ := Real.exp (γ*r)/n
      copies n k (P*Q) = 1 ∧ b n k Q = r ∧ copies n k Q = r+2 ∧
      ∃ G : ℤ[X],
        (∃ H, Separation n k Q r τ (modulus n k /ₘ cyclotomic (P*Q) ℤ) G H) ∧
        (P.minFac = 2 → ∃ H, Separation n k Q r τ ((X-1:ℤ[X])^k *
          ∏ d ∈ ((Icc 1 (4*k)).erase 1).filter IsPrimePow,
            cyclotomic d ℤ ^ copies n k d) G H) := by
  filter_upwards [(theorem_two ⟨⟨hP,hQ,hd⟩,ho⟩ hg hu).examples] with r hr
  intro he
  have hh := hr he
  obtain ⟨G,_,_,hp,hq⟩ := hh.data
  exact ⟨hh.listed,hh.right.1,hh.right.2,G,hp,hq⟩

end
end XII
