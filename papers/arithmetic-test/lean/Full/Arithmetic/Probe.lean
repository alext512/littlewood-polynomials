import Arithmetic.Continuity
import Arithmetic.Action
import Margin.Readback

/-! A bounded shift operator recovering one of a short list of distinct
phases from a sum with constant amplitudes. -/
namespace Arithmetic
open Finset Polynomial
noncomputable section

structure Spectrum {ι : Type} [Fintype ι] (F : Margin.Family ι) (D : ℕ) : Prop where
  positive : 0 < D
  size : Fintype.card ι ≤ D
  degree : ∀ i, F.cap i ≤ D
  injective : Function.Injective F.phase
  roots : ∀ i, ∃ d ∈ Icc 1 D, IsPrimitiveRoot (F.phase i) d

variable {ι : Type} [Fintype ι] {F : Margin.Family ι} {D b s t i : ℕ}
    {A : ℂ[X]} {u : ℕ → ℂ} {B : ℝ}

def phasor (F : Margin.Family ι) (c : ι → ℂ) (j : ℕ) := ∑ i, F.phase i ^ j * c i

theorem drive_phasor (A : ℂ[X]) (F : Margin.Family ι) (c : ι → ℂ) (t : ℕ) :
    drive A (phasor F c) t = ∑ i, F.phase i ^ t * c i * eval (F.phase i) A := by
  rw [drive_range _ _ _ (Nat.lt_succ_self _)]
  simp only [phasor,pow_add,eval_eq_sum_range,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem Spectrum.probe (h : Spectrum F D) (i : ι) (hb : D^3 ≤ b) :
    ∃ A : ℂ[X], Controlled A (2*b) 1 ∧ CoeffBound A (b:ℝ)⁻¹ ∧
      ∀ (c : ι → ℂ) (t : ℕ), ‖drive A (phasor F c) t‖ = ‖c i‖ := by
  have hb0 := (pow_pos h.positive 3).trans_le hb
  obtain ⟨d,hd,hz⟩ := h.roots i
  obtain ⟨hd0,hdD⟩ := mem_Icc.mp hd
  change 0 < d at hd0
  let z := F.phase i
  let A := packet z d D 1 * window z b
  have hs := packet_control hd0 hdD hz 1
  refine ⟨A,?_,?_,?_⟩
  · apply (hs.mul (window_control (F.unit i) hb0)).mono
    · rw [show D * (1*(D*D)) = D^3 by ring]
      omega
    · norm_num
  · simpa only [one_mul] using hs.coeff _ _ (window_coeff (F.unit i) hb0)
  · intro c t
    rw [drive_phasor,sum_eq_single i]
    · rw [show A = packet (F.phase i) d D 1 * window (F.phase i) b from rfl,eval_mul,
        packet_at hd0 hz,window_at (hz.ne_zero hd0.ne') hb0,one_mul,mul_one,norm_mul,
        norm_pow,F.unit,one_pow,one_mul]
    · intro j _ hne
      obtain ⟨e,he,hw⟩ := h.roots j
      have hh := packet_off hd0 hz he hw (h.injective.ne hne) 1
      rw [pow_one] at hh
      have hv : eval (F.phase j) (packet z d D 1) = 0 := dvd_iff_isRoot.mp hh
      rw [show A = packet z d D 1 * window z b from rfl,eval_mul,hv,zero_mul,mul_zero]
    · simp

theorem drive_mass (hc : CoeffBound A B) (ht : t + A.natDegree < s) (u : ℕ → ℂ) :
    ‖drive A u t‖ ≤ B * ∑ j ∈ range s, ‖u j‖ := by
  rw [drive_range _ _ _ (Nat.lt_succ_self _)]
  refine (norm_sum_le _ _).trans ?_
  calc _
      ≤ ∑ j ∈ range (A.natDegree+1), B * ‖u (t+j)‖ :=
        sum_le_sum fun j _ => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hc _) (norm_nonneg _)
    _ = B * ∑ j ∈ range (A.natDegree+1), ‖u (t+j)‖ := by rw [mul_sum]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hc.nonneg
      have he := sum_Ico_eq_sum_range (fun j => ‖u j‖) t (t+(A.natDegree+1))
      rw [Nat.add_sub_cancel_left] at he
      rw [← he]
      exact sum_le_sum_of_subset_of_nonneg (fun j hj => by
        obtain ⟨_,hb⟩ := mem_Ico.mp hj
        exact mem_range.mpr (by omega)) (fun _ _ _ => norm_nonneg _)

end
end Arithmetic
