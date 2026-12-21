import Sw.LeanSites

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Refinement
open Sieve
set_option exponentiation.threshold 6000000

variable {v : Tag} {p i j d k n r a b c m t β W M D R : ℕ} {s : Frame}
variable {F A S Z : ℤ[X]} {w : Symmetry.Seq ℝ}

open Symmetry Grid31 Reflection
variable {E : Finset ℕ} {u z : Word} {h l ρ : ℕ}

theorem mirror_sites {v : Seq ℝ}
    (j : Ready frame31 r n S A w)
    (pair : Paired n r A) (sy : SymCycle n r frame31.Q S) (even : Even n)
    (q : Aligned frame31 (r+1) n v A) (le : E ⊆ range n) (few : 2^299*E.card ≤ n)
    (p : ∀ i ∈ E, u i=1 ∨ u i= -1) (b : ∀ i, i ∉ E → |v i| ≤ 999/1000)
    (e : ∀ i ∈ E, v i=u i) (f : ∀ i ∈ E, turn n i ∈ E ∧ u (turn n i) = (-1)^r*u i) :
    ∃ B, AlignedSites n r S E u B (project n r v) ∧ WithReflection n r B (project n r v) := by
  obtain ⟨B,h,t,o⟩ := projected j sy pair even
  refine ⟨B,on_sites t le few p (project_aligned q h) ?_ ?_,
    fun i hi => ⟨o i hi,project_signed _ _ hi⟩⟩
  · intro i hi ne
    refine project_peak (b i ne) (b _ ?_) _
    intro k
    exact ne (by simpa only [turn_turn hi] using (f _ k).1)
  intro i hi
  rw [project_fixed (show v (turn n i) = (-1:ℝ)^r*v i by
    rw [e _ (f i hi).1,e i hi,(f i hi).2]; simp), e i hi]

theorem close_exact (p : Requests n E u) (c : Consistent n r E u) :
    ∃ B : Finset ℕ, ∃ v : Word, B ⊆ range n ∧ 2^299*B.card ≤ n ∧
      (∀ i ∈ B, v i = 1 ∨ v i = -1) ∧ E ⊆ B ∧ Follows E u v ∧
      (∀ i ∈ B, turn n i ∈ B ∧ v (turn n i) = (-1)^r*v i) ∧ B = E ∪ E.image (turn n) := by
  obtain ⟨B,v,le,few,sg,inc,sub,fixed⟩ := p.close c
  have g : E ∪ E.image (turn n) ⊆ B := by
    intro i hi
    rcases mem_union.mp hi with a|a
    · exact inc a
    obtain ⟨j,hj,rfl⟩ := mem_image.mp a
    exact (fixed _ (inc hj)).1
  refine ⟨_,v,g.trans le,(Nat.mul_le_mul_left _ (card_le_card g)).trans few,
    fun i hi => sg i (g hi),subset_union_left,sub,?_,rfl⟩
  intro i hi
  refine ⟨?_,(fixed _ (g hi)).2⟩
  rcases mem_union.mp hi with a|a
  · exact mem_union_right _ (mem_image_of_mem _ a)
  obtain ⟨j,hj,rfl⟩ := mem_image.mp a
  rw [turn_turn (mem_range.mp (p.within hj))]
  exact mem_union_left _ hj

theorem paper_71_signed (d : Design h l ρ z) (v : FaceLaw h ((-1)^wide_order l ρ) z)
    (p : Requests (h*large) E u) (c : Consistent (h*large) (wide_order l ρ) E u) :
    ∃ C f B w, C = E ∪ E.image (turn (h*large)) ∧ E ⊆ C ∧ Follows E u f ∧
      (∀ i ∈ C, f i = 1 ∨ f i = -1) ∧ (∀ i ∈ C, turn (h*large) i ∈ C) ∧
      AlignedSites (h*large) (wide_order l ρ) (plan31 z) C f B w ∧
      WithReflection (h*large) (wide_order l ρ) B w := by
  obtain ⟨β,e,t⟩ := d.budget
  have g := positive_length d.positive
  have sy : SymCycle (h*large) (wide_order l ρ) frame31.Q (plan31 z) :=
    tiles_flip z _ frame31.qpos g.2.2 v
  obtain ⟨a,y⟩ := (invoice g.1 e t (price_product h)).matching d.price d.usable sy
  have r := order_range d.pos d.last d.rem
  obtain ⟨B,w,j,mod4,x⟩ := precise31 a d.usable g.1 r.1 r.2
  obtain ⟨D,f,le,few,signs,inc,sub,fixed,closure⟩ := close_exact p c
  obtain ⟨b,eq,bd,hit,_⟩ := moved j x (enough d.positive) d.support le few signs
  obtain ⟨G,tag,u⟩ := mirror_sites j (y.change mod4) sy (even_large h)
    eq le few signs bd hit fixed
  exact ⟨D,f,G,_,closure,inc,sub,signs,fun i hi => (fixed i hi).1,tag,u⟩

end Refinement

end
end Shortest.Frequency
