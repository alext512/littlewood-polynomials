import LocalXII.Mix
import LocalXII.Smooth

namespace LocalXII
open Polynomial Finset SignReserve
noncomputable section

variable {n : ℕ} {σ : ℤ} {Q : ℝ[X]} {B : ℝ} {mode : Option ℤ}

theorem flip_sum {α : Type} [AddCommMonoid α] (n : ℕ) (f : ℕ → α) :
    ∑ i ∈ range n, f (n-1-i) = ∑ i ∈ range n, f i := by
  refine sum_nbij' (fun i => n-1-i) (fun i => n-1-i) ?_ ?_ ?_ ?_ ?_
  · intro i hi; simp only [mem_range] at *; omega
  · intro i hi; simp only [mem_range] at *; omega
  · intro i hi; simp only [mem_range] at *; omega
  · intro i hi; simp only [mem_range] at *; omega
  · exact fun _ _ => rfl

theorem flip_coeff_abs (unit : Bit σ) (Q : ℝ[X]) {i : ℕ} (hi : i < n) :
    |(C (σ:ℝ) * reflect (n-1) Q).coeff i| = |Q.coeff (n-1-i)| := by
  have sq : |(σ:ℝ)| = 1 := by exact_mod_cast unit.abs
  rw [coeff_C_mul,coeff_reflect,revAt_le (by omega),abs_mul,sq,one_mul]

theorem Patch.flip (p : Patch Q n B) (unit : Bit σ) :
    Patch (C (σ:ℝ) * reflect (n-1) Q) n B := by
  have deg := p.degree
  have dr := Arithmetic.reflect_le (by omega : Q.natDegree ≤ n-1)
  refine ⟨(natDegree_C_mul_le _ _).trans_lt (by omega),?_,?_⟩
  · refine le_trans (le_of_eq ?_) p.mass
    refine Eq.trans ?_ (flip_sum n (fun i => |Q.coeff i|))
    exact sum_congr rfl fun _ hi => flip_coeff_abs unit _ (mem_range.mp hi)
  · intro i hi
    rw [flip_coeff_abs unit Q hi]
    exact p.point _ (by omega)

theorem Patch.mix (p : Patch Q n B) (valid : ∀ σ, mode = some σ → Bit σ) :
    Patch (LocalXII.mix n Q mode) n (B+B) := by
  cases mode with
  | none =>
    have pos := (sum_nonneg (s:=range n) (f:=fun i => |Q.coeff i|)
      (fun _ _ => abs_nonneg _)).trans p.mass
    exact p.weaken (le_add_of_nonneg_right pos)
  | some σ => exact p.add (p.flip (valid _ rfl))

end
end LocalXII
