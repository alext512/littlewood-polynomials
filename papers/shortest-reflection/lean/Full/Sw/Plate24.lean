import Sw.Plate

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Refinement
open Sieve
set_option exponentiation.threshold 200000

variable {v : Tag} {p i j d k n r a b c m t W M D R : ℕ} {s : Frame}
variable {F A G S Z : ℤ[X]} {u y : ℤ} {B : List ℤ}

def plate : List ℤ := [6028,-9996,-8874,9996,9996,9996,-8085,-9996,-9996,-9061,9996,9996,9996,9996,-9061,-9996,-9996,-8085,9996,9996,9996,-8874,-9996,6028]
def quotient : List ℤ := [6028,38228,128166,302508,560220,860436,1130055,1290132,1290132,1130055,860436,560220,302508,128166,38228,6028]

theorem plate_data : plate.length = 24 ∧ quotient.sum = 8631546 := by decide +kernel

theorem plate_upper : ∀ t ∈ plate, |t| ≤ ((9996:ℕ):ℤ) := by
  simp only [plate,List.mem_cons,List.not_mem_nil,or_false]
  intro x hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem factor_plate (Z : ℤ[X]) :
    stencil plate Z = (Z-1)^8 * stencil quotient Z := by
  simp only [stencil,plate,quotient]
  norm_num
  ring

end Refinement

end
end Shortest.Frequency
