import Sw.Safety
import Sw.Alignment

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Smooth

open Symmetry

variable {m n k i : ℕ} {s : Frame}

theorem located (size : 2^115 ≤ n) (t : k+4*s.U^2 ≤ 2^55) (hi : i < n) :
    ∃ G : ℤ[X], s.complete k ∣ G ∧ G.natDegree < n ∧ 0 < G.coeff i ∧
      ∀ j, j ≠ i → (n:ℤ)*|G.coeff j| ≤ 2^120 * G.coeff i := by
  obtain ⟨F,u,l,a,h⟩ := column size t
  by_cases p : i+F.natDegree < n
  · have v : (X^i*F).coeff i = F.coeff 0 := by
      rw [coeff_X_pow_mul',if_pos le_rfl,Nat.sub_self]
    refine ⟨X^i*F,dvd_mul_of_dvd_right u _,
      natDegree_mul_le.trans_lt (by rwa [natDegree_X_pow]),v.symm ▸ a,?_⟩
    intro j hj
    rw [v,coeff_X_pow_mul']
    split
    · exact h _ (by omega)
    rw [abs_zero,mul_zero]
    exact mul_nonneg (by positivity) a.le
  have b : F.natDegree ≤ i := by omega
  have v : (reflect i F).coeff i = F.coeff 0 := by
    rw [coeff_reflect,revAt_le le_rfl,Nat.sub_self]
  refine ⟨reflect i F,mirror_div u b (s.complete_monic _).ne_zero (invert s k),
    (mirror_len b).trans_lt hi,by rw [v]; exact a,?_⟩
  intro j hj
  rw [v,coeff_reflect]
  apply h
  by_cases x : j ≤ i
  · rw [revAt_le x]; omega
  rw [revAt_eq_self_of_lt (by omega : i < j)]; omega

structure Neutral (s : Frame) (k n i : ℕ) (g : ℕ → ℝ) : Prop where
  center : g i = 1
  thin : ∀ j, j ≠ i → n*|g j| ≤ (2:ℝ)^120
  neutral : ∀ U : Seq ℝ, act (s.complete k) U = 0 →
    ∑ j ∈ range n, g j * U j = 0

theorem neutral (size : 2^115 ≤ n) (t : k+4*s.U^2 ≤ 2^55) (hi : i < n) :
    ∃ g, Neutral s k n i g := by
  obtain ⟨F,d,l,a,h⟩ := located size t hi
  have p : 0 < (F.coeff i:ℝ) := by exact_mod_cast a
  refine ⟨fun j => (F.coeff j:ℝ)/F.coeff i,div_self p.ne',?_,?_⟩
  · intro j hj
    rw [abs_div,abs_of_pos p,←mul_div_assoc,div_le_iff₀ p]
    exact_mod_cast h j hj
  intro U hu
  have y := congrFun (act_kill d hu) 0
  rw [act_range F U 0 l] at y
  simp only [zero_add,Pi.zero_apply] at y
  simp_rw [div_mul_eq_mul_div]
  rw [←sum_div,y,zero_div]

end Smooth

end
end Shortest.Frequency
