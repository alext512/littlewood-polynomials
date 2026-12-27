import LocalXII.ScaleQ

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Cost
open SignReserve Schedule Compression
open scoped Classical
variable {n d s j D u v q b : ℕ} {m g : ℕ → ℕ} {mode : Option ℤ}
  {L P G T : ℤ[X]} {A B W : ℝ[X]} {x y : ℝ}

theorem Scales.rem (a : Scales q A) (hp : P.Monic) :
    Scales q (A %ₘ P.map toReal) := by
  intro i
  have rep := pack_back (P:=A) (Nat.lt_succ_self _)
  rw [← rep,pack,in_sum _ (hp.map toReal),finset_sum_coeff]
  refine whole_sum _ _ (fun j _ => ?_)
  rw [term_mod P hp,coeff_C_mul,coeff_map]
  simpa only [Nat.mul_one] using (a j).mul (integer 1 (((X^j)%ₘ P).coeff i))

theorem Scales.clip (a : Scales q A) (b : ℕ) :
    Scales q (Compression.clip b A) := by
  intro i
  rw [Compression.clip,Compression.site]
  split <;> first | exact a i | exact whole_zero _

theorem Scales.hasse (a : Scales q A) (j : ℕ) : Scales q (hasseDeriv j A) := by
  intro i
  rw [hasseDeriv_coeff]
  simpa using (integer 1 ↑((i+j).choose j)).mul (a (i+j))

theorem Scales.gap (a : Scales q A) (mode : Option ℤ) (T : ℤ[X]) :
    Scales (2*q) (Schedule.gap mode T A) := by
  apply (a.sub (mapped q T)).lin
  cases mode with
  | none => exact ⟨2,by norm_num [half]⟩
  | some => exact ⟨1,by norm_num [half]⟩

theorem Scales.amp (a : Scales q A) (j : ℕ) (Z : ℕ) (p : 0 < Z) (i : ℕ) :
    Whole (q*Z^j) (Compression.amplitude s j Z A i) := by
  have h := (a.hasse j).rem (cyclotomic.monic s ℤ)
  rw [map_cyclotomic] at h
  rw [Compression.amplitude,traces,shadow,← Nat.cast_pow]
  apply Whole.divide _ (pow_pos p j)
  refine whole_sum _ _ (fun t _ => ?_)
  simpa using (h t).mul (integer 1 (traceInt s (t+(j+(s-i%s)))))

end Cost

end
end LocalXII
