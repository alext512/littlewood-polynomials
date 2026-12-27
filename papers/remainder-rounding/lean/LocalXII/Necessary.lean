import LocalXII.Hasse

namespace LocalXII
open Polynomial Finset Arithmetic
noncomputable section

namespace Spec

variable {n k d j : ℕ} {w : ℕ → ℤ}

theorem necessary (hn : 0 < n) (hw : Obstruction.Signs n w)
    (ord : (X-1)^k ∣ Obstruction.polynomial n w) : k < T n ∧ B n k ≤ n := by
  obtain ⟨Q,he⟩ := ord
  have two : (X-1:Two[X])^k * Q.map modTwo = ones Two n := by
    rw [← signs_parity hw,he]
    simp
  have first : k < T n := (binary_limit hn).mp (two ▸ dvd_mul_right _ _)
  refine ⟨first,?_⟩
  have h : logB n k ≤ Real.log (n:ℝ) := by
    apply csSup_le
    · exact ⟨_,Set.mem_insert _ _⟩
    rintro a (rfl|⟨d,hd,od,ne,rfl⟩)
    · by_contra! h
      have hh := dyad_force hn hw he h
      have div : (X-1:Two[X])^(k+spend (r n k)) ∣ ones Two n := by
        rw [← two,pow_add]
        exact mul_dvd_mul_left _ hh
      have spent := (binary_limit hn).mp div
      have lower : T n-1-k < spend (r n k) := cut_break _
      omega
    · exact odd_force hn hw he hd od ne
  exact (Real.exp_le_exp.mpr h).trans_eq (Real.exp_log (by positivity))

end Spec

end
end LocalXII
