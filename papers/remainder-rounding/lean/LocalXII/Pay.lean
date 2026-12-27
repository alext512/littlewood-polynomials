import LocalXII.Twins

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Direct
open SignReserve
open scoped Classical
open Input Eliminate
variable {P H V U L G T : ℤ[X]} {n d D m r : ℕ} {mode : Option ℤ}
theorem decoded {S : Sheet} {x : Point} (h : Eliminate.Fits S r m x) :
    Eliminate.Fits S r m (fun j => ((encode m x).coeff j:F)) := by
  intro i hi
  refine Eq.trans ?_ (h i hi)
  refine sum_congr rfl fun j hj => ?_
  dsimp only [encode]
  rw [pack_coeff _ (mem_range.mp hj),Int.cast_natCast,ZMod.natCast_zmod_val]

def odd_bits (P H : ℤ[X]) (n : ℕ) (mode : Option ℤ) :=
  encode P.natDegree (Eliminate.solve P.natDegree P.natDegree (grid P H n mode))

theorem lifted_bits (d : Decision P H n mode V U) :
    Binary P (odd_bits P H n mode) ∧ System P H (odd_bits P H n mode) n mode := by
  obtain ⟨even,h⟩ := (binary_iff _ _ _ _ _).mp d.checks
  exact ⟨encoded _,(binary_iff _ _ _ _ _).mpr ⟨even,decoded (solve_correct h)⟩⟩

def quarter (d : ℕ) (Q : ℤ[X]) := pack d (fun i => Q.coeff i / 4)

theorem quarter_exact (h : Input.Short P T) (dv : (4:ℤ[X]) ∣ T) :
    T = 4*quarter P.natDegree T := by
  ext i
  rw [show (4:ℤ[X]) = C 4 by rw [map_ofNat],coeff_C_mul,quarter,Compression.site]
  split
  next hi => exact (Int.mul_ediv_cancel' ((four_iff h).mp dv i hi)).symm
  next hi => rw [h i (by omega),mul_zero]

def pay (P H : ℤ[X]) (n : ℕ) (mode : Option ℤ) :=
  let v := odd_bits P H n mode
  quarter P.natDegree (debt P H n mode v)

theorem pay_exact (hp : P.Monic) (d : Decision P H n mode V U) :
    Decision P H n mode (odd_bits P H n mode) (pay P H n mode) := by
  obtain ⟨b,h⟩ := lifted_bits d
  exact ⟨b,h,quarter_exact (short_rem hp _) (((solve_iff hp H n mode b).mpr h).2)⟩

end Direct

end
end LocalXII
