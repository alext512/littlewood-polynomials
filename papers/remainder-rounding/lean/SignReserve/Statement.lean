import SignReserve.Result

namespace SignReserve
open Finset Polynomial
noncomputable section

/-- Conversion between a vector box and its literal simultaneous equations. -/
theorem box_coordinates {r : ℕ} {V : ℕ → Fin r → ℤ} {T : Finset ℕ}
    {c : ℝ} {a : Fin r → ℤ} :
    Box V T c (toR a) ↔ ∃ z : ℕ → ℝ, (∀ i ∈ T, |z i| ≤ c) ∧
        ∀ j, ∑ i ∈ T, z i * (V i j : ℝ) = (a j : ℝ) := by
  simp only [Box,funext_iff,sum_apply,Pi.smul_apply,smul_eq_mul,realCol,toR]

/-- End-to-end statement in coordinates. There is no auxiliary hypothesis about
a spanning basis, kernel, solution of a linear program, or integer image. -/
theorem coordinate_statement (L : ℤ[X]) (d : ℕ)
    (degree : L.natDegree = d) (pos : 1 ≤ d) (constant : L.eval 0 = 1)
    (total : L.eval 1 = 0) (coeffs : ∀ i, L.coeff i = 0 ∨ L.coeff i = 1 ∨ L.coeff i = -1) :
    ∃! G : ℤ[X], G.Monic ∧
      (∀ b, 1 ≤ b → b ≤ d+1 → G ∣ expand ℤ b L) ∧
      (∀ H : ℤ[X], (∀ b, 1 ≤ b → b ≤ d+1 → H ∣ expand ℤ b L) → H ∣ G) ∧
      1 ≤ G.natDegree ∧ G.natDegree ≤ d ∧
      ∀ n : ℕ, ∀ B : Finset ℕ, B ⊆ range n →
      ∃ S : Finset ℕ, ∀ q : ℕ, q.Prime → d < q → q ≤ 2*d →
      let m := q*(32*(d+1)^6)+1
      let budget := 2*d*(m+2*d^2+2*d)*m*(1+Nat.log 2 n)
      let V := fun i : ℕ => fun j : Fin G.natDegree => ((X^i : ℤ[X]) %ₘ G).coeff j.val
      let E := range n \ (S ∪ B)
      16*d^2*(budget+B.card+1) ≤ n →
      32*(d+1)^6 < n ∧ S ⊆ range n ∧ Disjoint S B ∧ S.card ≤ budget ∧
      (∀ v : Fin G.natDegree → ℤ,
        (∃ z : ℕ → ℝ, ∑ i ∈ range n, |z i| ≤ G.natDegree ∧
          ∀ j, ∑ i ∈ range n, z i * (V i j : ℝ) = (v j : ℝ)) →
        ∃ g : ℕ → ℤ, (∀ i ∈ S, g i = 1 ∨ g i = -1) ∧
          ∀ j, ∑ i ∈ S, g i * V i j = 2 * v j) ∧
      ∀ p : ℕ → ℤ, (∀ i ∈ B, p i = 1 ∨ p i = -1) →
      ∀ a : Fin G.natDegree → ℤ,
      let outside := ∃ z : ℕ → ℝ, (∀ i ∈ E, |z i| ≤ 1) ∧
          ∀ j, ∑ i ∈ E, z i * (V i j : ℝ) = ((a j - ∑ i ∈ B, p i * V i j : ℤ) : ℝ)
      ((∃ z : ℕ → ℝ, (∀ i < n, |z i| ≤ 1-8*(d:ℝ)^2*(budget+2*(B.card:ℝ))/n) ∧
         ∀ j, ∑ i ∈ range n, z i * (V i j : ℝ) = (a j : ℝ)) → outside) ∧
      ((∀ j, (2:ℤ) ∣ a j - ∑ i ∈ range n, V i j) → outside →
        ∃ f : ℕ → ℤ, (∀ i < n, f i = 1 ∨ f i = -1) ∧ (∀ i ∈ B, f i = p i) ∧
          ∀ j, ∑ i ∈ range n, f i * V i j = a j) := by
  have signed : Signed L d := ⟨pos,degree,(coeff_zero_eq_eval_zero L).trans constant,total,coeffs⟩
  obtain ⟨G,g,unique⟩ := signed.gcd
  have reindex (H : ℤ[X]) : (∀ b, 1 ≤ b → b ≤ d+1 → H ∣ expand ℤ b L) ↔
      ∀ i < d+1, H ∣ expand ℤ (i+1) L := by
    constructor
    · exact fun h i hi => h (i+1) (by omega) hi
    · rintro h (zero | b) lo hi
      · omega
      exact h b hi
  refine ⟨G,⟨g.monic,(reindex G).mpr g.divides,
    fun H h => g.greatest H ((reindex H).mp h),(g.rank signed).1,(g.rank signed).2,?_⟩,?_⟩
  · intro n B sub
    obtain ⟨S,works⟩ := simultaneous signed g sub
    refine ⟨S,?_⟩
    intro q pr lo hi m budget V E long
    have w := works q pr lo hi long
    have jsize : budget+B.card+1 ≤ n := le_trans
      (Nat.le_mul_of_pos_left _ (by positivity : 0 < 16*d^2)) long
    have large : N d < budget := J_big pos pr.pos n
    refine ⟨lt_of_lt_of_le large (by omega),w.sites,w.avoid,w.count,?_,?_⟩
    · rintro v ⟨z,mass,eq⟩
      have light : Light V n v := by
        refine ⟨z,mass,?_⟩
        funext j
        simpa only [realCol,toR,Pi.smul_apply,smul_eq_mul,sum_apply] using eq j
      obtain ⟨f,bits,val⟩ := w.universal v light
      refine ⟨f,bits,fun j => ?_⟩
      simpa only [Pi.smul_apply,smul_eq_mul,sum_apply] using congrFun val j
    intro p bits a outside
    have out : Box V E 1 (toR (a - ∑ i ∈ B, p i • V i)) ↔ outside := by
      rw [box_coordinates]
      simp only [outside,Pi.sub_apply,sum_apply,Pi.smul_apply,smul_eq_mul]
    constructor
    · rintro ⟨z,cap,eq⟩
      exact out.mp (w.exterior p bits a (box_coordinates.mpr
        ⟨z,fun i h => cap i (mem_range.mp h),eq⟩))
    · intro odd ok
      obtain ⟨f,sg,keep,val⟩ := w.lift p bits a odd (out.mpr ok)
      refine ⟨f,fun i h => sg i (mem_range.mpr h),keep,fun j => ?_⟩
      simpa only [Pi.smul_apply,smul_eq_mul,sum_apply] using congrFun val j
  · intro H h
    exact unique H ⟨h.1,(reindex H).mp h.2.1,fun K e => h.2.2.1 K ((reindex K).mpr e)⟩

end
end SignReserve
