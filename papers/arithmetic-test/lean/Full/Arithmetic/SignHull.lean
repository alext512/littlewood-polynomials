import Arithmetic.SignChanges
import Mathlib.Analysis.Convex.Combination

/-! Convex hulls of low-change vertices. The input filter can be a
single progression, the full grid or any subset of the sites. -/
namespace Arithmetic.Body
open Finset
open scoped Classical
noncomputable section

variable {n d J k : ℕ} {A : Fin n → Vector d} {c : ℝ} {y : Vector d}

def patterns (A : Fin n → Vector d) (s : Finset (Fin n)) (J k : ℕ) (c : ℝ) :=
  (fun f => output A s (vertex c f)) '' {f | Simple J k f}

theorem finite_patterns (A : Fin n → Vector d) (s : Finset (Fin n)) (J k : ℕ) (c : ℝ) :
    (patterns A s J k c).Finite := (Set.toFinite _).image _

theorem vertex_mem (hc : 0 ≤ c) (f : Bits n) : vertex c f ∈ cube n c := by
  apply mem_cube.mpr
  intro j
  unfold vertex
  split <;> simp [abs_of_nonneg hc]

theorem patterns_subset (A : Fin n → Vector d) (s : Finset (Fin n)) (J k : ℕ) (hc : 0 ≤ c) :
    patterns A s J k c ⊆ body A s c := by
  rintro _ ⟨f,_,rfl⟩
  exact ⟨_,vertex_mem hc f,rfl⟩

theorem Along.hull (h : Along A J k) (s : Finset (Fin n)) (hc : 0 ≤ c) :
    body A s c = convexHull ℝ (patterns A s J k c) := by
  apply Set.Subset.antisymm _ (convexHull_min (patterns_subset _ _ _ _ hc) (convex _ _ _))
  intro y hy
  by_contra hn
  obtain ⟨L,v,hv,he⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
    (finite_patterns A s J k c).isCompact_convexHull.isClosed hn
  have hh := hv _ (subset_convexHull ℝ _ (show output A s (vertex c (favorite L A)) ∈
    patterns A s J k c from ⟨_,h.simple L,rfl⟩))
  rw [favorite_vertex,optimum_value] at hh
  exact (not_lt_of_ge (support_le hy L)) (hh.trans he)

theorem scale_patterns (A : Fin n → Vector d) (s : Finset (Fin n)) (J k : ℕ) (c : ℝ) :
    patterns A s J k c = (fun x => c • x) '' patterns A s J k 1 := by
  have he (f : Bits n) : vertex c f = c • vertex 1 f := by
    funext j
    simp [vertex,mul_ite]
  unfold patterns
  rw [Set.image_image]
  simp only [he,map_smul]

theorem scale_body (A : Fin n → Vector d) (s : Finset (Fin n)) (hc : 0 ≤ c) :
    body A s c = (fun x => c • x) '' body A s 1 := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    rcases hc.eq_or_lt with rfl|hc
    · have h : x = 0 := by
        ext j
        exact abs_nonpos_iff.mp (mem_cube.mp hx j)
      exact ⟨_,⟨0,mem_cube.mpr (by simp),rfl⟩,by simp [h]⟩
    · refine ⟨_,⟨c⁻¹ • x,mem_cube.mpr ?_,rfl⟩,?_⟩
      · intro j
        rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_inv,abs_of_pos hc]
        exact (inv_mul_le_iff₀ hc).mpr (by simpa using mem_cube.mp hx j)
      · dsimp only
        rw [← map_smul,smul_inv_smul₀ hc.ne' x]
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    refine ⟨c • x,mem_cube.mpr ?_,map_smul _ _ _⟩
    intro j
    rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg hc]
    exact mul_le_of_le_one_right hc (mem_cube.mp hx j)

def progression (n J r : ℕ) := Finset.univ.filter fun j : Fin n => j.val % J = r

theorem output_split (A : Fin n → Vector d) (x : Vector n) (hJ : 0 < J) :
    ∑ r ∈ range J, output A (progression n J r) x = output A univ x :=
  sum_fiberwise_of_maps_to (s := univ) (g := fun j : Fin n => j.val % J)
    (fun j _ => mem_range.mpr (Nat.mod_lt j.val hJ)) (fun j => x j • A j)

theorem body_split (hJ : 0 < J) :
    y ∈ body A univ c ↔ ∃ z : ℕ → Vector d,
      (∀ r < J, z r ∈ body A (progression n J r) c) ∧ ∑ r ∈ range J, z r = y := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨fun r => output A (progression n J r) x,fun r _ => ⟨x,hx,rfl⟩,output_split A x hJ⟩
  · rintro ⟨z,hz,rfl⟩
    unfold body at hz
    simp only [Set.mem_image] at hz
    choose! x hx he using hz
    let u : Vector n := fun j => x (j.val%J) j
    refine ⟨u,mem_cube.mpr (fun j => mem_cube.mp (hx _ (Nat.mod_lt _ hJ)) j),?_⟩
    rw [← output_split A u hJ]
    apply sum_congr rfl
    intro r hr
    rw [← he r (mem_range.mp hr),output_eq,output_eq]
    exact sum_congr rfl fun j hj => by rw [show u j = x r j by simp [u,(mem_filter.mp hj).2]]

theorem Along.sum_hull (h : Along A J k) (hJ : 0 < J) (hc : 0 ≤ c) :
    y ∈ body A univ c ↔ ∃ z : ℕ → Vector d,
      (∀ r < J, z r ∈ convexHull ℝ (patterns A (progression n J r) J k c)) ∧
        ∑ r ∈ range J, z r = y := by
  rw [body_split hJ]
  simp only [h.hull _ hc]

end
end Arithmetic.Body
