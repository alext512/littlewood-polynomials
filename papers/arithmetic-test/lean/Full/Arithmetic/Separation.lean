import Margin.Readback
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation

/-! Strict separation in the finite support power coordinates. Use the
product topology throughout. Only the finite rectangular data set indexed
by the row caps enters the separating functional. -/
namespace Arithmetic
open Finset
open scoped Classical
noncomputable section

namespace Dual

variable {ι : Type} {F : Margin.Family ι} {N : ℕ} {B : ℝ} {w v : ℕ → ℝ}

abbrev Output (ι : Type) := ι → ℕ → ℂ

def data (F : Margin.Family ι) (N : ℕ) : (ℕ → ℝ) →ₗ[ℝ] Output ι where
  toFun := fun u i r => if r ≤ F.cap i then F.moment N u i r else 0
  map_add' := by
    intro u v
    funext i r
    simp only [Pi.add_apply,Margin.Family.moment,Complex.ofReal_add,add_mul,sum_add_distrib]
    split <;> simp
  map_smul' := by
    intro c u
    funext i r
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,Margin.Family.moment,
      Complex.real_smul,Complex.ofReal_mul,mul_assoc,← mul_sum]
    split <;> simp

theorem data_apply (F : Margin.Family ι) (N : ℕ) (u : ℕ → ℝ) (i : ι) (r : ℕ) :
    data F N u i r = if r ≤ F.cap i then F.moment N u i r else 0 := rfl

theorem continuous_data (F : Margin.Family ι) (N : ℕ) : Continuous (data F N) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro r
  simp only [data_apply]
  split
  · unfold Margin.Family.moment
    fun_prop
  · exact continuous_const

theorem data_eq : data F N v = data F N w ↔ Margin.SameData F N v w := by
  constructor
  · intro h i r hr
    have := congrFun (congrFun h i) r
    rwa [data_apply,data_apply,if_pos hr,if_pos hr] at this
  · intro h
    funext i r
    rw [data_apply,data_apply]
    split
    · exact h _ _ ‹_›
    · rfl

def slot (i : ι) (r : ℕ) (z : ℂ) : Output ι := fun j t => if j = i ∧ t = r then z else 0

variable [Fintype ι]

theorem data_sum (F : Margin.Family ι) (N : ℕ) (w : ℕ → ℝ) :
    data F N w = ∑ i, ∑ r ∈ range (F.cap i+1), slot i r (F.moment N w i r) := by
  funext j t
  simp only [data_apply,sum_apply,slot]
  rw [sum_eq_single j]
  · simp [Nat.lt_succ_iff]
  · intro i _ h
    simp [Ne.symm h]
  · simp

def coeff (L : Output ι →L[ℝ] ℝ) (i : ι) (r : ℕ) : ℂ :=
  ⟨L (slot i r 1), -L (slot i r Complex.I)⟩

omit [Fintype ι] in
theorem slot_value (L : Output ι →L[ℝ] ℝ) (i : ι) (r : ℕ) (z : ℂ) :
    L (slot i r z) = (coeff L i r * z).re := by
  have he : slot i r z = z.re • slot i r 1 + z.im • slot i r Complex.I := by
    funext j t
    by_cases h : j=i ∧ t=r
    · simp [slot,h,Complex.real_smul]
    · simp [slot,h]
  rw [he,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,Complex.mul_re]
  simp only [coeff]
  ring

theorem read (L : Output ι →L[ℝ] ℝ) (F : Margin.Family ι) (N : ℕ) (w : ℕ → ℝ) :
    L (data F N w) = Margin.Readback.score F (coeff L) N w := by
  rw [data_sum,Margin.Readback.score]
  simp only [map_sum,Complex.re_sum,slot_value]

def cube (B : ℝ) : Set (ℕ → ℝ) := Set.Icc (fun _ => -B) (fun _ => B)

theorem raw (F : Margin.Family ι) (N : ℕ) (w : ℕ → ℝ) (hB : 0 ≤ B) :
    Margin.Readback.Raw F N w B := by
  intro hf
  have hx : data F N w ∉ (data F N) '' cube B := by
    rintro ⟨v,hv,he⟩
    exact hf ⟨v,fun j _ => abs_le.mpr ⟨hv.1 j,hv.2 j⟩,data_eq.mp he⟩
  have hc : Convex ℝ (cube B) := convex_Icc _ _
  have hk : IsCompact (cube B) := isCompact_Icc
  obtain ⟨L,c,hL,hc⟩ := geometric_hahn_banach_closed_point
    (hc.linear_image (data F N)) (hk.image (continuous_data F N)).isClosed hx
  refine ⟨coeff L,?_⟩
  intro v hv
  let V := fun j => if j < N then v j else 0
  have he : data F N V = data F N v := by
    apply data_eq.mpr
    intro i r _
    exact sum_congr rfl fun j hj => by simp [V,mem_range.mp hj]
  have hV : V ∈ cube B := by
    have hh (j : ℕ) : |V j| ≤ B := by
      unfold V
      split_ifs with h
      · exact hv j h
      · rwa [abs_zero]
    exact ⟨fun j => (abs_le.mp (hh j)).1,fun j => (abs_le.mp (hh j)).2⟩
  rw [← read,← read]
  exact (hL _ ⟨V,hV,he⟩).trans hc

end Dual

end
end Arithmetic
