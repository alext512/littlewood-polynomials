import LocalXII.Wave

namespace LocalXII
open Polynomial Finset Arithmetic
noncomputable section

variable {s D j Z R n : ℕ} {b g : ℕ → ℕ} {B : ℝ} {Q : ℂ[X]}

/-- The sum in (8). Each wave includes the modulated difference except
for the long averaging window. -/
def signal (s D j Z R : ℕ) (g : ℕ → ℕ) (Q : ℂ[X]) :=
  ∑ z ∈ primitiveRoots s ℂ, wave s D j Z g Q z * window z R

theorem signal_in (hs : s ∈ Icc 1 D) (le : ∀ i ∈ Icc 1 D, b i ≤ g i)
    (Z R : ℕ) (Q : ℂ[X]) :
    (layers D b).map toC ∣ signal s D (b s) Z R g Q := by
  exact Finset.dvd_sum fun _ hz =>
    wave_dvd hs ((mem_primitiveRoots (mem_Icc.mp hs).1).mp hz) le Z R Q

theorem signal_value (hs : s ∈ Icc 1 D) (here : g s = j+1)
    (r : 0 < R) (p : 0 < Z) (Q : ℂ[X]) {z} (hz : IsPrimitiveRoot z s) :
    jet z j (signal s D j Z R g Q) = jet z j Q := by
  have pos := (mem_Icc.mp hs).1
  rw [signal,jet_sum,sum_eq_single_of_mem z ((mem_primitiveRoots pos).mpr hz)]
  · exact wave_jet pos hz r p _ _ _ _
  · intro w hw hne
    exact wave_out pos ((mem_primitiveRoots pos).mp hw) hs hz hne.symm here _ _ _

theorem signal_control (hs : s ∈ Icc 1 D) (r : 0 < R)
    (count : ∑ i ∈ Icc 1 D, g i ≤ D) (pos : 0 ≤ B)
    (size : ∀ z, IsPrimitiveRoot z s → ‖jet z j Q‖ ≤ B) (Z : ℕ) :
    let T := (s.totient:ℝ) * (B * (2/(Z:ℝ))^j)
    Controlled (signal s D j Z R g Q) (j*Z + D^3 + R) T ∧
    CoeffBound (signal s D j Z R g Q) (T/R) := by
  dsimp only
  unfold signal
  rw [← Complex.card_primitiveRoots s]
  constructor
  · apply Controlled.sum _ _ (by positivity)
    intro z hz
    have pr := (mem_primitiveRoots (mem_Icc.mp hs).1).mp hz
    have wave := wave_control hs pr count (size z pr) Z
    simpa only [mul_one] using wave.mul (window_control (primitive_norm (mem_Icc.mp hs).1 pr) r)
  · rw [mul_div_assoc]
    apply CoeffBound.sum
    intro z hz
    have pr := (mem_primitiveRoots (mem_Icc.mp hs).1).mp hz
    have wave := wave_control hs pr count (size z pr) Z
    rw [div_eq_mul_inv]
    exact wave.coeff _ _ (window_coeff (primitive_norm (mem_Icc.mp hs).1 pr) r)

theorem raise_copy (hs : s ∈ Icc 1 D) (fits : ∀ t ∈ Icc 1 D, b t ≤ D)
    (keep : (layers D b).map toC ∣ Q)
    (hit : ∀ z, IsPrimitiveRoot z s → jet z (b s) Q = 0) :
    (layers D b * cyclotomic s ℤ).map toC ∣ Q := by
  obtain ⟨A,rfl⟩ := keep
  rw [Polynomial.map_mul,map_cyclotomic]
  apply mul_dvd_mul_left
  apply cyclo_dvd_values (mem_Icc.mp hs).1
  intro z hz
  have hz' := hit z hz
  rw [layers_side hs hz,mul_assoc,jet_factor,eval_mul] at hz'
  exact (mul_eq_zero.mp hz').resolve_left (side_ne hs hz fits)

theorem signal_match (hs : s ∈ Icc 1 D) (here : g s = b s + 1)
    (le : ∀ t ∈ Icc 1 D, b t ≤ g t) (fits : ∀ t ∈ Icc 1 D, b t ≤ D)
    (r : 0 < R) (p : 0 < Z) {A : ℝ[X]} (keep : (layers D b).map toReal ∣ A) :
    (layers D b * cyclotomic s ℤ).map toReal ∣
      project (signal s D (b s) Z R g (A.map rC)) - A := by
  refine project_congr ?_
  rw [rC_toReal]
  apply raise_copy hs fits
  · have old := Polynomial.map_dvd rC keep
    rw [rC_toReal] at old
    exact dvd_sub (signal_in hs le _ _ _) old
  · intro z hz
    rw [jet_sub,signal_value hs here r p _ hz,sub_self]

end
end LocalXII
