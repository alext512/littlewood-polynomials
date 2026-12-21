import Sw.TrimRead

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Refinement
open Sieve
set_option exponentiation.threshold 6000000

variable {v : Tag} {p i j d k n r a b c m t β W M D R : ℕ} {s : Frame}
variable {F A S Z : ℤ[X]} {w : Symmetry.Seq ℝ}

open Symmetry Reflection
variable {u U : Seq ℝ} {E : Finset ℕ} {f : Word}

open Criteria

open Little

theorem paper_47 (lo : 1 ≤ r) (hi : r ≤ H) :
    ∃ B w, Trimmed frame3 r small B w ∧ ThinTests frame3 (r+1) small w B ∧
      (Odd r → WithReflection small r B w) := by
  obtain ⟨B,w,t,p⟩ := matched_narrow lo hi
  by_cases e : Odd r
  · obtain ⟨F,_,h,u⟩ := projected_small t (p e) even_size
    exact ⟨F,_,h,thin_zero h.equal,fun _ i hi => ⟨u i hi,project_signed _ _ hi⟩⟩
  exact ⟨B,w,t,thin_zero t.equal,fun odd => (e odd).elim⟩

theorem Trimmed.success (t : Trimmed frame3 r n A w)
    (anti : Odd r → WithReflection n r A w) (hi : r ≤ H) (hn : 2^61181 ≤ n)
    (upper : n ≤ 2^61182) (even : Even n) :
    ∃ y : Fin n → ℤ, Signs n (extendFin y) ∧ Exact n r (extendFin y) ∧
      (Odd r → Prescribed n r (extendFin y)) ∧ ∀ j : Fin (r+1),
        Reflection.moment n (extendFin y) j.val =
          Reflection.moment n (extendFin (valuesOf A n)) j.val := by
  apply lemma_four hi (le_trans (by decide : 2 ≤ 2^61181) hn) upper even
    (fun odd => anti_both (anti odd) odd) _ _ (on_powers t.equal) _
    (meets_both hi hn _ t.equal _)
  · intro j
    exact (t.flat j.val).trans (by norm_num)
  · exact fun i => t.odd.sign i.val i.isLt
  rw [exact_iff,polynomial_at t.len]
  exact t.moment.at_order

theorem via_paper (lo : 1 ≤ r) (hi : r ≤ H) : Reflection.Supplied small r := by
  obtain ⟨B,w,t,_,p⟩ := paper_47 lo hi
  obtain ⟨y,a,b,c,_⟩ := t.success p hi size small_binary.2.le even_size
  exact ⟨_,a,b,fun o => (prescribed_odd o).mp (c o)⟩

end Refinement

end
end Shortest.Frequency
