import Arithmetic.Location

/-! Uniform discrete conditioning of phase-polynomial families. -/
namespace Arithmetic
open Finset Polynomial
noncomputable section

def train {ι : Type} [Fintype ι] (F : Margin.Family ι) (Q : ι → ℂ[X]) (s j : ℕ) :=
  phasor F (fun i => eval (Margin.node s j : ℂ) (Q i)) j

variable {ι : Type} [Fintype ι] {F : Margin.Family ι} {D b s t i : ℕ}
    {x S : ℝ} {Q : ι → ℂ[X]}

theorem phasor_change (F : Margin.Family ι) (j : ℕ) (u v : ι → ℂ) (S : ℝ)
    (h : ∀ i, ‖u i - v i‖ ≤ S) :
    ‖phasor F u j - phasor F v j‖ ≤ Fintype.card ι * S := by
  rw [phasor,phasor,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  refine le_trans (sum_le_card_nsmul _ _ S ?_) (by simp)
  intro i _
  rw [← mul_sub,norm_mul,norm_pow,F.unit,one_pow,one_mul]
  exact h i

theorem node_mem (hi : i < s) : Margin.node s i ∈ Set.Icc (0:ℝ) 1 :=
  ⟨(Margin.node_pos (by omega : 0 < s) i).le,Margin.node_le (mem_range.mpr hi)⟩

theorem variation_cost (hD : 0 < D) (hb : 0 < b) (he : 1024*D^4*b ≤ s)
    (hS : 0 ≤ S) :
    (D:ℝ) * (smoothCost D * S * ((2*(b:ℝ)+1)/s)) ≤ S/2 := by
  have hs : (0:ℝ) < s := by exact_mod_cast (show 0 < s from (by positivity : 0 < 1024*D^4*b).trans_le he)
  have he' : (1024:ℝ)*D^4*b ≤ s := by exact_mod_cast he
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
  calc _
      ≤ (D:ℝ) * ((48*(D:ℝ)^3) * S * ((3*(b:ℝ))/s)) := by
        gcongr
        · exact smoothCost_le hD
        · linarith
    _ = S * ((144*(D:ℝ)^4*b)/s) := by ring
    _ ≤ S * (1/2) := by
      apply mul_le_mul_of_nonneg_left _ hS
      rw [div_le_iff₀ hs]
      linarith [mul_nonneg (by positivity : 0 ≤ (D:ℝ)^4) (Nat.cast_nonneg (α := ℝ) b)]
    _ = _ := by ring

theorem Spectrum.frozen (h : Spectrum F D) (hb : 0 < b) (he : 1024*D^4*b ≤ s)
    (hs : 0 ≤ S) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hQ : ∀ i, (Q i).natDegree ≤ D) (hu : ∀ i, OnUnit (Q i) S) :
    ∃ t, t+2*b < s ∧ ∀ j ≤ 2*b,
      ‖train F Q s (t+j) - phasor F (fun i => eval (x:ℂ) (Q i)) (t+j)‖ ≤ S/2 := by
  obtain ⟨t,ht,hd⟩ := probe_site (probeLen_short h.positive hb he) hx
  refine ⟨t,ht,fun j hj => ?_⟩
  refine (phasor_change F _ _ _ (smoothCost D * S * ((2*(b:ℝ)+1)/s)) ?_).trans ?_
  · intro i
    exact ((hu i).lip (hQ i) (node_mem (by omega : t+j < s)) hx).trans
      (mul_le_mul_of_nonneg_left (hd j hj) (mul_nonneg (smoothCost_pos D).le hs))
  · exact (mul_le_mul_of_nonneg_right (by exact_mod_cast h.size)
      (by have := smoothCost_pos D; positivity)).trans (variation_cost h.positive hb he hs)

theorem Spectrum.conditioning (h : Spectrum F D) (hs : spacious s D)
    (hQ : ∀ i, (Q i).natDegree ≤ D) (i : ι) :
    OnUnit (Q i) (condition D * ((∑ j ∈ range s, ‖train F Q s j‖) / s)) := by
  letI : Nonempty ι := ⟨i⟩
  obtain ⟨l,x,hx,hu⟩ := column_max Q
  let S := ‖eval (x:ℂ) (Q l)‖
  let b := probeLen s D
  have ht := hs.large h.positive
  have hb : 0 < b := (pow_pos h.positive 3).trans_le ht
  have hs0 := hs.pos h.positive
  have hS : 0 ≤ S := norm_nonneg _
  obtain ⟨t,ht',he⟩ := h.frozen hb (probeLen_le s D) hS hx hQ hu
  obtain ⟨A,hA,hc,hv⟩ := h.probe l ht
  let u := train F Q s
  let v := phasor F (fun i => eval (x:ℂ) (Q i))
  have ha := hA.action (u-v) t (S/2) he
  rw [map_sub,Pi.sub_apply,one_mul] at ha
  have hg := norm_sub_norm_le (drive A v t) (drive A u t)
  rw [norm_sub_rev] at hg
  have hw : ‖drive A v t‖ = S := hv _ t
  rw [hw] at hg
  have hq := drive_mass hc ((Nat.add_le_add_left hA.degree t).trans_lt ht') u
  rw [← div_eq_inv_mul,le_div_iff₀ (by positivity)] at hq
  have hu' : S/2 ≤ ‖drive A u t‖ := by linarith
  intro y hy
  refine (hu i y hy).trans ?_
  change S ≤ condition D * ((∑ j ∈ range s, ‖u j‖) / s)
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  have hp := mul_le_mul_of_nonneg_right (hs.pay h.positive) hS
  have hh := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right hu' (Nat.cast_nonneg (α := ℝ) b)).trans hq)
    (by unfold condition; positivity : 0 ≤ condition D)
  linarith

end
end Arithmetic
