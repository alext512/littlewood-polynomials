import Arithmetic.SignHull

/-! A finite dimension bound for convex combinations. We use the
coordinates (1,v) and move the weights until one becomes zero. -/
namespace Arithmetic.Body
open Finset
open scoped Classical
noncomputable section

variable {n d J k : ℕ} {A : Fin n → Vector d} {c : ℝ} {y : Vector d}
variable {s : Finset (Vector d)}

def augmented (x : Vector d) (i : Option (Fin d)) : ℝ :=
  match i with
  | none => 1
  | some j => x j

theorem dependence (hs : d+1 < s.card) :
    ∃ b : Vector d → ℝ, (∑ x ∈ s, b x) = 0 ∧ (∑ x ∈ s, b x • x) = 0 ∧
      ∃ x ∈ s, 0 < b x := by
  have hn : ¬ LinearIndependent ℝ (fun x : s => augmented x.val) := by
    intro hl
    have := hl.fintype_card_le_finrank
    simp only [Fintype.card_coe,Module.finrank_pi,Fintype.card_option,Fintype.card_fin] at this
    exact not_le_of_gt hs this
  obtain ⟨g,hg,x,hx⟩ := Fintype.not_linearIndependent_iff.mp hn
  let b : Vector d → ℝ := fun v => if h : v ∈ s then g ⟨v,h⟩ else 0
  have h0 : ∑ v ∈ s, b v = 0 := by
    rw [← sum_coe_sort]
    simpa [sum_apply,augmented,b] using congrFun hg none
  refine ⟨b,h0,?_,exists_pos_of_sum_zero_of_exists_nonzero b h0
    ⟨x.val,x.property,by simpa [b] using hx⟩⟩
  ext i
  rw [← sum_coe_sort]
  simpa [sum_apply,augmented,b] using congrFun hg (some i)

theorem reduce_weights (hs : d+1 < s.card) (hy : y ∈ convexHull ℝ (s : Set (Vector d))) :
    ∃ t ⊂ s, y ∈ convexHull ℝ (t : Set (Vector d)) := by
  obtain ⟨w,hw,ht,hv⟩ := Finset.mem_convexHull'.mp hy
  obtain ⟨b,h0,h1,hb⟩ := dependence hs
  have hp : (s.filter fun x => 0 < b x).Nonempty := by
    obtain ⟨x,hx,he⟩ := hb
    exact ⟨x,mem_filter.mpr ⟨hx,he⟩⟩
  obtain ⟨z,hz,hmin⟩ := exists_min_image _ (fun x => w x / b x) hp
  obtain ⟨hz,hpos⟩ := mem_filter.mp hz
  let δ := w z / b z
  have hd : 0 ≤ δ := div_nonneg (hw z hz) hpos.le
  let u := fun x => w x - δ * b x
  have hu : u z = 0 := sub_eq_zero.mpr (div_mul_cancel₀ _ hpos.ne').symm
  refine ⟨s.erase z,erase_ssubset hz,Finset.mem_convexHull'.mpr ⟨u,?_,?_,?_⟩⟩
  · intro x hx
    have he := (mem_erase.mp hx).2
    apply sub_nonneg.mpr
    by_cases h : 0 < b x
    · exact (le_div_iff₀ h).mp (hmin x (mem_filter.mpr ⟨he,h⟩))
    · exact (mul_nonpos_of_nonneg_of_nonpos hd (le_of_not_gt h)).trans (hw _ he)
  · rw [sum_erase s hu]
    simp only [u,sum_sub_distrib,← mul_sum,ht,h0,mul_zero,sub_zero]
  · rw [sum_erase_eq_sub hz,hu,zero_smul,sub_zero]
    simp only [u,sub_smul,mul_smul,sum_sub_distrib,← smul_sum,hv,h1,smul_zero,sub_zero]

theorem short_combination (hy : y ∈ convexHull ℝ (s : Set (Vector d))) :
    ∃ t ⊆ s, t.card ≤ d+1 ∧ y ∈ convexHull ℝ (t : Set (Vector d)) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases le_or_gt s.card (d+1) with he|he
    · exact ⟨s,Subset.refl s,he,hy⟩
    obtain ⟨t,ht,hy⟩ := reduce_weights he hy
    obtain ⟨u,hu,hd,h⟩ := ih t ht hy
    exact ⟨u,hu.trans ht.1,hd,h⟩

def Mix (A : Fin n → Vector d) (J k : ℕ) (c : ℝ) (y : Vector d) : Prop :=
  ∃ l ≤ d+1, ∃ (f : Fin l → Bits n) (w : Fin l → ℝ),
    (∀ i, Simple J k (f i)) ∧ (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      ∑ i, w i • output A univ (vertex c (f i)) = y

theorem Along.mix (h : Along A J k) (hc : 0 ≤ c) :
    y ∈ body A univ c ↔ Mix A J k c y := by
  constructor
  · intro hy
    rw [h.hull _ hc] at hy
    have hs := finite_patterns A univ J k c
    rw [← hs.coe_toFinset] at hy
    obtain ⟨t,ht,hd,hm⟩ := short_combination hy
    obtain ⟨w,hw,hsum,he⟩ := Finset.mem_convexHull'.mp hm
    let e := (Fintype.equivFinOfCardEq (Fintype.card_coe t)).symm
    have hx : ∀ i : Fin t.card, ∃ f, Simple J k f ∧ output A univ (vertex c f) = (e i).val :=
      fun i => hs.mem_toFinset.mp (ht (e i).property)
    choose f hf hz using hx
    refine ⟨t.card,hd,f,fun i => w (e i).val,hf,fun i => hw _ (e i).property,?_,?_⟩
    · exact (e.sum_comp (fun x => w x.val)).trans ((sum_coe_sort _ _).trans hsum)
    · simp only [hz]
      exact (e.sum_comp (fun x => w x.val • x.val)).trans
        ((sum_coe_sort t (fun x => w x • x)).trans he)
  · rintro ⟨l,_,f,w,_,hw,h1,rfl⟩
    exact (convex _ _ _).sum_mem (fun i _ => hw i) h1
      (fun i _ => ⟨_,vertex_mem hc (f i),rfl⟩)

end
end Arithmetic.Body
