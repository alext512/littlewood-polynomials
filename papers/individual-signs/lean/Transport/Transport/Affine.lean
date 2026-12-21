import Transport.Powers

/-! A fixed tuple and fixed weights are used for each orbit. Moving
a correction uses the tuple of indices. -/
namespace Transport

open Finset

variable {d : ℕ}

def indices (i : Fin d) : ℤ := i.val

def IsReading (x : Fin d → ℤ) (z : Rearr d → ℤ) : Prop :=
  ∃ (c : ℤ) (a : Fin d → ℤ), ∀ σ, z σ = c + ∑ i, a i * x (σ i)

variable {x : Fin d → ℤ} {z v : Rearr d → ℤ}

theorem reading_cancel (hz : IsReading x z) {h : ℕ} (hh : h < d.choose 2) :
    ∑ σ, parity σ * z σ ^ h = 0 := by
  obtain ⟨c, a, ha⟩ := hz
  simp only [ha]
  exact eq10 c a x h hh

theorem raw_cancel (c : ℤ) (a : Fin d → ℤ) (h : ℕ)
    (hh : h < d * (d - 1) / 2) :
    ∑ σ : Rearr d, parity σ * (c + ∑ i, a i * (↑(σ i).val : ℤ)) ^ h = 0 :=
  eq10 c a indices h (by rwa [Nat.choose_two_right])

theorem constant_reading (x : Fin d → ℤ) (c : ℤ) :
    IsReading x (fun _ => c) :=
  ⟨c, fun _ => 0, by simp⟩

theorem slot_reading (x : Fin d → ℤ) (i : Fin d) :
    IsReading x (fun σ => x (σ i)) :=
  ⟨0, fun j => if i = j then 1 else 0, by simp [ite_mul]⟩

theorem add_reading (hz : IsReading x z) (hv : IsReading x v) :
    IsReading x (fun σ => z σ + v σ) := by
  obtain ⟨c, a, ha⟩ := hz
  obtain ⟨b, f, hf⟩ := hv
  refine ⟨c + b, fun i => a i + f i, fun σ => ?_⟩
  simp only [ha, hf, add_mul, sum_add_distrib]
  ring

theorem scale_reading (r : ℤ) (hz : IsReading x z) :
    IsReading x (fun σ => r * z σ) := by
  obtain ⟨c, a, ha⟩ := hz
  refine ⟨r * c, fun i => r * a i, fun σ => ?_⟩
  simp only [ha, mul_add, mul_sum, mul_assoc]

theorem sub_reading (hz : IsReading x z) (hv : IsReading x v) :
    IsReading x (fun σ => z σ - v σ) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using add_reading hz (scale_reading (-1) hv)

theorem sum_reading {I : Type*} (s : Finset I) (f : I → Rearr d → ℤ)
    (hf : ∀ i ∈ s, IsReading x (f i)) :
    IsReading x (fun σ => ∑ i ∈ s, f i σ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using constant_reading x 0
  | @insert i t hi ih =>
    simp only [sum_insert hi]
    exact add_reading (hf i (mem_insert_self i t)) (ih fun j hj => hf j (mem_insert_of_mem hj))

/-- A fixed offset can include the unpermuted part of a good site. -/
theorem good_reading (j t c : ℤ) (a x : Fin d → ℤ) :
    IsReading x (fun σ => j + t * (c + ∑ i, a i * x (σ i))) :=
  add_reading (constant_reading x j) (scale_reading t ⟨c, a, fun _ => rfl⟩)

end Transport
