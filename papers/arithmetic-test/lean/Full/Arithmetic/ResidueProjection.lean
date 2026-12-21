import Arithmetic.CyclicMeans

/-! Conditional expectation on the product of time and an arithmetic period. -/
namespace Arithmetic.ContinuousTime
open MeasureTheory Finset
open Residues (mean)
noncomputable section

def cycle (J : ℕ) (F : Profile) : Profile := fun r => F (r % J)

def condition (J L : ℕ) (F : Profile) : Profile :=
  fun r t => projectRow J L (fun k => F k t) r

def means (F : Profile) (r : ℕ) := timeMean (F r)

structure RegularProfile (J : ℕ) (F : Profile) (B : ℝ) : Prop where
  pos : 0 < J
  per : Function.Periodic F J
  bound : Bounded J F B

variable {J L M : ℕ} {F : Profile} {B : ℝ}

theorem integrable_mean (hf : ∀ r < J, IntervalIntegrable (F r) volume 0 1) :
    IntervalIntegrable (fun t => mean J (fun r => F r t)) volume 0 1 := by
  have h := IntervalIntegrable.sum (range J) (fun r hr => hf r (mem_range.mp hr))
  simpa only [mean,sum_apply] using h.div_const (J:ℝ)

theorem integral_mean (hf : ∀ r < J, IntervalIntegrable (F r) volume 0 1) :
    (∫ t in (0:ℝ)..1, mean J fun r => F r t) = mean J (fun r => timeMean (F r)) := by
  unfold mean timeMean
  rw [intervalIntegral.integral_div]
  simp only [intervalIntegral.integral_of_le zero_le_one]
  rw [MeasureTheory.integral_finset_sum (range J)
    (fun r hr => (hf r (mem_range.mp hr)).1)]

theorem RegularProfile.all (h : RegularProfile J F B) (r : ℕ) : OnUnit (F r) B := by
  rw [← period_mod h.per r]
  exact h.bound _ (Nat.mod_lt r h.pos)

theorem RegularProfile.mono (h : RegularProfile J F B) {C : ℝ} (hb : B ≤ C) :
    RegularProfile J F C :=
  ⟨h.pos,h.per,fun r _ => ⟨(h.all r).meas,fun t ht => ((h.all r).bound t ht).trans hb⟩⟩

theorem RegularProfile.at_time (h : RegularProfile J F B) (t : ℝ) :
    Function.Periodic (fun r => F r t) J := fun r => by dsimp; rw [h.per r]

theorem RegularProfile.periodic_means (h : RegularProfile J F B) :
    Function.Periodic (ContinuousTime.means F) J := h.per.comp timeMean

theorem cycle_regular (hp : 0 < J) (hf : Bounded J F B) : RegularProfile J (cycle J F) B :=
  ⟨hp,fun r => by rw [cycle,cycle,Nat.add_mod_right],
    fun r _ => hf _ (Nat.mod_lt r hp)⟩

theorem cycle_same (J : ℕ) (F : Profile) (z : ℂ) (i : ℕ) :
    spectrum J (cycle J F) z i = spectrum J F z i := by
  unfold spectrum
  congr 1
  exact sum_congr rfl fun r hr => by rw [cycle,Nat.mod_eq_of_lt (mem_range.mp hr)]

theorem RegularProfile.conditioned (h : RegularProfile J F B) (hp : 0 < L) :
    RegularProfile L (condition J L F) B := by
  refine ⟨hp,fun r => ?_,fun r _ => ⟨?_,?_⟩⟩
  · funext t
    exact project_periodic (h.at_time t) L r
  · exact (measurable_sum (range J) (f := fun d => F (r+d*L))
      (fun d _ => (h.all _).meas)).div_const (J:ℝ)
  · intro t ht
    exact project_bound (h.at_time t) h.pos (fun i _ => (h.all i).bound _ ht) L r

theorem RegularProfile.condition_means (h : RegularProfile J F B) (L : ℕ) :
    means (condition J L F) = projectRow J L (means F) := by
  funext r
  exact integral_mean (J := J) (F := fun d => F (r+d*L)) (fun d _ => (h.all _).integrable)

theorem RegularProfile.condition_coefficient (h : RegularProfile J F B) (L r i : ℕ) :
    coefficient (condition J L F r) i = projectRow J L (fun k => coefficient (F k) i) r := by
  simp only [coefficient,condition,projectRow,div_mul_eq_mul_div,sum_mul]
  exact integral_mean (J := J) (F := fun d t => F (r+d*L) t * weight i t)
    (fun d _ => (h.all _).integrable.mul_continuousOn (weight_cont i).continuousOn)

theorem project_phase {u : ℕ → ℝ} {z : ℂ} (h : Function.Periodic u J)
    (hJ : 0 < J) (hL : L ∣ J) (hz : z^L = 1) :
    mean L (fun i => (projectRow J L u i:ℂ) * z^i) =
      mean J (fun i => (u i:ℂ)*z^i) := by
  have he : Function.Periodic (fun i : ℕ => z^i) L := fun i => by simp [pow_add,hz]
  have hw : Function.Periodic (fun i => (projectRow J L u i:ℂ)*z^i) L :=
    ((project_periodic h L).comp Complex.ofReal).mul he
  rw [← mean_reduce hw hL hJ]
  have hs (d : ℕ) : ∑ i ∈ range J, (u (i+d*L):ℂ)*z^i =
      ∑ i ∈ range J, (u i:ℂ)*z^i := by
    have hh := period_sum ((h.comp Complex.ofReal).mul (repeats he hL)) (d*L)
    simp only [Pi.mul_apply,Function.comp_apply,pow_add,pow_mul' z d L,hz,one_pow,mul_one] at hh
    exact hh
  simp only [mean,projectRow,Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_natCast,
    div_mul_eq_mul_div,← sum_div,sum_mul]
  rw [sum_comm]
  simp only [hs,sum_const,card_range,nsmul_eq_mul,
    mul_div_cancel_left₀ _ (by exact_mod_cast hJ.ne' : (J:ℂ) ≠ 0)]

theorem RegularProfile.condition_spectrum (h : RegularProfile J F B) (hL : L ∣ J)
    {z : ℂ} (hz : z^L = 1) (i : ℕ) :
    spectrum L (condition J L F) z i = spectrum J F z i := by
  simp only [spectrum,h.condition_coefficient]
  exact project_phase (u := fun k => coefficient (F k) i) (h.per.comp (fun f => coefficient f i))
    h.pos hL hz

end
end Arithmetic.ContinuousTime
