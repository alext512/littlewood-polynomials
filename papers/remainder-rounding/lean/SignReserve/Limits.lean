import SignReserve.Digits
import SignReserve.Oracle

namespace SignReserve
open Finset Polynomial
noncomputable section

def innerBits (d n : ℕ) := pointBits (n+n) n (lpBits d n)
def outerBits (d n : ℕ) := pointBits n d (rhsBits d n)

variable {L G : ℤ[X]} {d n q u a w b : ℕ} {D : DetFn G.natDegree}

theorem grid_bound (g : GcdOf L d G) (h : Signed L d) (size : w ≤ n)
    (inside : ∀ i < w, grid q u a i < n) {c : ZV w} (cap : ∀ i, |c i| ≤ (n:ℤ))
    (j : Fin G.natDegree) :
    |gridValue (column G) q u a c j| ≤ 2^rhsBits d n := by
  rw [gridValue,sum_apply]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ : Fin w, (n:ℤ)*2^entryBits d n := by
      apply sum_le_sum
      intro i _
      rw [Pi.smul_apply,smul_eq_mul,abs_mul]
      exact mul_le_mul (cap i) (entry_bound g h (inside i i.isLt).le j)
        (abs_nonneg _) (Int.natCast_nonneg _)
    _ ≤ 2^rhsBits d n := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,rhsBits,pow_add,pow_add _ n n,mul_assoc]
      have le : (w:ℤ) ≤ n := by exact_mod_cast size
      exact mul_le_mul (le.trans (int_two n).le)
        (mul_le_mul_of_nonneg_right (int_two n).le (by positivity)) (by positivity) (by positivity)

theorem baseline_bound (g : GcdOf L d G) (h : Signed L d)
    (cd : IsDet D) (pr : q.Prime) (lo : d < q) (large : G.natDegree ≤ w)
    (inside : ∀ i < w, grid q u a i < n)
    {x : ZV G.natDegree} (amountSize : ∀ j, |x j| ≤ 2^rhsBits d n) (i : Fin w) :
    |baseline D (column G) q u a w x i| ≤ 2^coordBits d n := by
  let U := sample (column G) (block G.natDegree q u a)
  have ind : LinearIndependent ℝ (fun i => toR (U i)) := block_independent g h pr lo u a
  have cap (i j) : |U i j| ≤ 2^rhsBits d n :=
    col_cap g h (inside _ (i.isLt.trans_le large)) j
  have ratio := cd.ratio (g.rank h).2 cap (rows_det ind) amountSize
  change |pad (r:=G.natDegree) (fun j => ⌊coords D U x j⌋) i.val| ≤ _
  unfold pad
  split
  next hi => simpa only [Rat.floor_cast] using ratio.floor ⟨i.val,hi⟩
  next => rw [abs_zero]; positivity

theorem outer_query (g : GcdOf L d G) (h : Signed L d) {S : Finset ℕ}
    (sub : S ⊆ range n) {E : OuterFn G.natDegree} (he : ShortOuter E)
    {x : ZV G.natDegree} (box : Box (column G) S 1 (toR x)) :
    ∃ z : ℕ → ℝ, (∀ i ∈ S, |z i| ≤ 1) ∧ ∑ i ∈ S, z i • realCol (column G) i = toR x ∧
      (interior S z).card ≤ G.natDegree ∧
      (∀ i ∈ S, rounded E (column G) S x i = near (z i)) ∧
      Short (outerBits d n) (fun i : ↥S => z i) := by
  let V := restrictTo (column G) S
  have eq (z : ℕ → ℝ) : ∑ i ∈ S, z i • realCol V i = ∑ i ∈ S, z i • realCol (column G) i :=
    sum_congr rfl fun i hi => by simp [V,realCol,restrictTo,hi]
  have ok : Box V S 1 (toR x) := by
    obtain ⟨f,cap,rep⟩ := box
    exact ⟨f,cap,(eq f).trans rep⟩
  obtain ⟨z,cap,rep,few,agree,sm⟩ := he V S x ok
  have high (i : ℕ) (hi : i ∈ S) (j) : |V i j| ≤ 2^rhsBits d n := by
    rw [show V i = column G i from if_pos hi]
    exact col_cap g h (mem_range.mp (sub hi)) j
  have lim := sm _ high (box_bound g h sub box)
  exact ⟨z,cap,(eq z).symm.trans rep,few,agree,lim.weaken (pointBits_mono
    ((card_le_card sub).trans_eq (card_range n)) (g.rank h).2 _)⟩

end
end SignReserve
