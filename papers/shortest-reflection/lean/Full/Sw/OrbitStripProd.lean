import Sw.OrbitStrip

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Conjugates
open Edge

variable {p j d e n t i : ℕ} {A B : ℤ[X]} {ζ : ℂ}

theorem strip_at (pd : 0 < d) (pt : 1 < t) (b : ℕ) :
    b*d ∈ (strip d t).filter (d ∣ ·) ↔ b ∈ t.divisors.erase 1 := by
  rw [mem_filter,strip_iff pd pt,mem_erase,Nat.mem_divisors]
  have dvd : b*d ∣ d ↔ b = 1 := by
    conv_lhs => rhs; rw [←one_mul d]
    rw [mul_dvd_mul_iff_right pd.ne',Nat.dvd_one]
  rw [dvd,mul_dvd_mul_iff_right pd.ne']
  have a := dvd_mul_left d b
  have := (Nat.zero_lt_of_lt pt).ne'
  tauto

theorem strip_product (pd : 0 < d) (pt : 1 < t) :
    ∏ b ∈ t.divisors.erase 1, size d (phi (b*d)) = (t:ℝ)^d.totient := by
  calc
    _ = ∏ e ∈ (strip d t).filter (d ∣ ·), size d (phi e) := by
      apply prod_bij (fun i _ => i*d)
      · exact fun i hi => (strip_at pd pt i).mpr hi
      · intro i _ j _ eq
        exact Nat.eq_of_mul_eq_mul_right pd eq
      · intro e he
        obtain ⟨i,rfl⟩ := (mem_filter.mp he).2
        rw [Nat.mul_comm d i] at he ⊢
        exact ⟨i,(strip_at pd pt i).mp he,rfl⟩
      · exact fun i _ => rfl
    _ = ∏ e ∈ strip d t, size d (phi e) := by
      apply prod_subset (filter_subset _ _)
      intro e he h
      exact unrelated pd (Nat.pos_of_mem_divisors (mem_sdiff.mp he).1)
        (fun m => h (mem_filter.mpr ⟨he,m⟩)) ((strip_iff pd pt).mp he).2
    _ = _ := strip_norm pd pt

end Conjugates

end
end Shortest.Frequency
