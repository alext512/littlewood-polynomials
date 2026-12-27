import XII.OddRestore
import XII.Tuning

/-! One integral update per row, including exact assignment at t, then simultaneous restoration on F. -/
namespace XII
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

variable {P Q n k L r d t Z : ℕ} {m : ℕ → ℕ} {B H G : ℤ[X]} {z : ℂ} {τ : ℝ}

def highCap (n k d : ℕ) : ℝ := 4*(payment n k d:ℝ)*d

def Pin (P Q n k L t Z : ℕ) (τ : ℝ) (d : ℕ) (G : ℤ[X]) : Prop :=
  if d = t then cyclotomic d ℤ ∣ G - assigned P Z n k t τ
  else if initialOrder P Q L d then cyclotomic d ℤ ^ copies n k d ∣ G
  else ∀ z : ℂ, IsPrimitiveRoot z d → ‖aeval z G‖ ≤ highCap n k d

theorem Pin.transfer (h : Pin P Q n k L t Z τ d H)
    (hd : 0 < d) (ha : 0 < copies n k d) (he : cyclotomic d ℤ ^ copies n k d ∣ G-H) :
    Pin P Q n k L t Z τ d G := by
  unfold Pin at h ⊢
  split_ifs at h ⊢
  · exact telescope_dvd ((dvd_pow_self _ ha.ne').trans he) h
  · simpa only [sub_add_cancel] using dvd_add he h
  intro z hz
  rw [row_congr ha hd hz he]
  exact h z hz

theorem assign_row (ht : t ∈ Icc 1 (4*k)) (hh : cyclotomic t ℤ ∣ H)
    (P Z : ℕ) (τ : ℝ) :
    ∃ B, cyclotomic t ℤ ∣
      H+2*coRows (4*k) (copies n k) t * B - assigned P Z n k t τ := by
  obtain ⟨A,hA⟩ := scalar_iff.mp (co_scalar ht (copies n k))
  let C₀ := (rounds n k t τ:ℤ[X]) * wordPoly ℤ t (pattern P Z)
  refine ⟨A*C₀,?_⟩
  have he : assigned P Z n k t τ = 2*(key (copies n k) (4*k) t:ℤ[X]) * C₀ := by
    simp only [assigned,units,Nat.cast_mul,Nat.cast_ofNat,C₀,payment,mul_assoc]
  rw [he,show H+2*coRows (4*k) (copies n k) t*(A*C₀) -
      2*(key (copies n k) (4*k) t:ℤ[X])*C₀ =
      H - ((key (copies n k) (4*k) t:ℤ[X]) - coRows (4*k) (copies n k) t*A)*(2*C₀) by ring]
  exact dvd_sub hh (dvd_mul_of_dvd_left hA _)

theorem Tuned.each_pin (h : Tuned P Q r n k L t Z τ) (d : ℕ) :
    ∃ B, d ∈ Icc 1 (4*k) → Pin P Q n k L t Z τ d
      (seed P Q n k L + 2*coRows (4*k) (copies n k) d * B) := by
  by_cases hd : d ∈ Icc 1 (4*k)
  · unfold Pin
    split_ifs with he hi
    · subst d
      have hh := seed_zero (n:=n) h.idx h.reserved
      rw [h.simple,pow_one] at hh
      obtain ⟨B,hB⟩ := assign_row (n:=n) h.idx hh P Z τ
      exact ⟨B,fun _ => hB⟩
    · exact ⟨0,fun _ => by rw [mul_zero,add_zero]; exact seed_zero hd hi⟩
    obtain ⟨B,hB⟩ := even_round (mem_Icc.mp hd).1 (co_scalar hd (copies n k))
      (payment_pos _ _ _) (seed P Q n k L)
    exact ⟨B,fun _ => hB⟩
  exact ⟨0,fun e => (hd e).elim⟩

structure FullData (P Q n k L t Z : ℕ) (τ : ℝ) (G : ℤ[X]) : Prop where
  word : OddWord n k false G
  pin : ∀ d ∈ Icc 1 (4*k), 0 < copies n k d → Pin P Q n k L t Z τ d G

theorem Tuned.prepare (h : Tuned P Q r n k L t Z τ) :
    ∃ G, FullData P Q n k L t Z τ G := by
  choose B hB using h.each_pin
  obtain ⟨G,hG,hg⟩ := h.restore h.monic dvd_rfl
    (combine_even _ k (copies n k) B h.seed_even)
  refine ⟨G,hG,fun d hd ha => (hB _ hd).transfer (mem_Icc.mp hd).1 ha ?_⟩
  exact telescope_dvd ((h.row_dvd (mem_Icc.mp hd).1).trans hg) (co_update _ _ _ _ hd)

end
end XII
