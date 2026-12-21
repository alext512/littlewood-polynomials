import Arithmetic.Drop
import Arithmetic.ActivePrimes

/-! Spectral effect of a projection, with discarded characters tested on
the ambient residue space. -/
namespace Arithmetic.ContinuousTime
open Finset
noncomputable section

variable {J L m n k d p : ℕ} {a B : ℝ} {F : Profile} {z : ℂ}

theorem spectrum_vanish (hf : Function.Periodic F L) (hl : L ∣ J) (hz : z^J = 1)
    (hne : z^L ≠ 1) (i : ℕ) : spectrum J F z i = 0 := by
  let v (r : ℕ) := (coefficient (F r) i : ℂ) * z^r
  have hp : Function.Periodic (fun r : ℕ => z^r) J := fun r => by simp [pow_add,hz]
  have hv : Function.Periodic v J :=
    ((repeats hf hl).comp (fun f => (coefficient f i : ℂ))).mul hp
  have he : (∑ r ∈ range J, v r)*z^L = ∑ r ∈ range J, v r := by
    conv => rhs; rw [← period_sum hv L]
    rw [sum_mul]
    exact sum_congr rfl fun r _ => by simp only [v,hf r,pow_add,mul_assoc]
  have h0 : ∑ r ∈ range J, v r = 0 := by
    by_contra hn
    exact hne ((mul_eq_left₀ hn).mp he)
  exact (congrArg (· / (J:ℂ)) h0).trans (zero_div _)

theorem RegularProfile.condition_exact (h : RegularProfile J F B) (hl : L ∣ J)
    (hz : z^J = 1) (i : ℕ) :
    spectrum J (condition J L F) z i =
      if z^L = 1 then spectrum J F z i else 0 := by
  have hf := (h.conditioned (Nat.pos_of_dvd_of_pos hl h.pos)).per
  split_ifs with he
  · rw [← h.condition_spectrum hl he i]
    have hp : Function.Periodic (fun r : ℕ => z^r) L := fun r => by simp [pow_add,he]
    exact mean_reduce ((hf.comp (fun f => (coefficient f i : ℂ))).mul hp) hl h.pos
  exact spectrum_vanish hf hl hz he i

theorem Drop.projected (ha : Drop m k a J) (h : RegularProfile (shortModulus m k a) F B)
    (hd : d ∈ insert 1 (short m k a)) (hz : IsPrimitiveRoot z d) (i : ℕ) :
    spectrum (shortModulus m k a) (condition (shortModulus m k a) J F) z i =
      if d ∣ J then spectrum (shortModulus m k a) F z i else 0 := by
  have he : z^(shortModulus m k a) = 1 :=
    fixed (fun _ hx => dvd_lcm (f:=id) hx) hd hz.pow_eq_one
  simp only [h.condition_exact ha.divides he,hz.pow_eq_one_iff_dvd]

theorem active_drop (m n k : ℕ) (a : ℝ) :
    Drop m k a ((active m n k a).lcm id) := by
  refine ⟨lcm_dvd fun _ hd => dvd_lcm (f:=id) (active_short _ _ _ _ hd),fun d hd hn => ?_⟩
  exact dvd_lcm (f:=id) (mem_active.mpr ⟨hd,.inl hn⟩)

theorem Drop.erased (hl : Large m p.minFac) (n k : ℕ) (a : ℝ) :
    Drop m k a (((active m n k a).erase p).lcm id) := by
  refine ⟨lcm_dvd fun _ hd => dvd_lcm (f:=id) (active_short _ _ _ _ (mem_erase.mp hd).2),
    fun d hd hn => ?_⟩
  have he : d ≠ p := by rintro rfl; exact hn hl
  exact dvd_lcm (f:=id) (mem_erase.mpr ⟨he,mem_active.mpr ⟨hd,.inl hn⟩⟩)

theorem Drop.retain (ha : Drop m k a J) (hm : Broad m) (hk : k ≤ cap m)
    (h : RegularProfile (shortModulus m k a) F B) {G : Polynomial ℤ} {E : ℝ} {r : Bool}
    (hg : Admissible n r (orderPoly m k) (listPoly (short m k a)) G)
    (hf : Approximation m n k (shortModulus m k a) (short m k a) G F E) :
    let F' := condition (shortModulus m k a) J F
    RegularProfile J F' B ∧
    Admissible n r (orderPoly m k) (listPoly (retainedFor m k J)) G ∧
    Approximation m n k J (retainedFor m k J) G F' E :=
  ⟨h.conditioned ha.pos,hg.restrict (ha.sub hm hk),
    hf.conditioned h ha.divides (ha.sub hm hk) (ha.cut hm hk).keep⟩

end
end Arithmetic.ContinuousTime
