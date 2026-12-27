import LocalXII.NetWindow

namespace LocalXII
open Polynomial Finset
noncomputable section

namespace Sampling
open scoped Classical
variable {d n r m k j i u q b t a h v : ℕ} {p : ℂ[X]} {x y : ℝ}

theorem small_ratio (hd : 0 < d) (hm : 0 < m) (diff : t ≤ (d^3+1)*m) :
    (t:ℝ) / ↑(stride d m) ≤ 1 / (16*d) := by
  have pp : (0:ℝ) < ↑(stride d m) := by exact_mod_cast stride_pos hd hm
  rw [div_le_div_iff₀ pp (by positivity),one_mul]
  exact_mod_cast (show t * (16*d) ≤ stride d m by
    rw [mul_comm,stride]; exact Nat.mul_le_mul_left _ diff)

theorem frame (hd : 0 < d) (hm : 0 < m) (hi : i < n) (p : Nearby d n i j m) :
    ∃ (z : ℂ) (x : ℝ), 0 ≤ x ∧ x ≤ 1 / (16*d) ∧
      (↑(j*m:ℕ):ℂ) = i + z*x ∧ ∀ t < d, ∃ l < n, (l:ℂ) = i + z*node t := by
  have nz : (stride d m:ℂ) ≠ 0 := by exact_mod_cast (stride_pos hd hm).ne'
  have fit (t : ℕ) (h : t < d) : stride d m * t^2 ≤ width d m :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h.le _)
  rcases p with ⟨le,low,high⟩|⟨le,low,high⟩
  · refine ⟨stride d m, (↑(j*m-i:ℕ):ℝ)/↑(stride d m),by positivity,small_ratio hd hm (by omega),?_,?_⟩
    · push_cast
      rw [mul_div_cancel₀ _ nz,Nat.cast_sub low]
      push_cast
      ring
    · intro t h
      exact ⟨i+stride d m*t^2,by have := fit t h; omega,by unfold node; push_cast; rfl⟩
  · refine ⟨-(stride d m:ℂ), (↑(i-j*m:ℕ):ℝ)/↑(stride d m),by positivity,small_ratio hd hm (by omega),?_,?_⟩
    · push_cast
      rw [neg_mul,mul_div_cancel₀ _ nz,Nat.cast_sub low]
      push_cast
      ring
    · intro t h
      refine ⟨i-stride d m*t^2,by omega,?_⟩
      rw [Nat.cast_sub ((fit t h).trans le)]
      unfold node
      push_cast
      ring

theorem difference (deg : p.natDegree < d) (hm : 0 < m) (hi : i < n)
    (close : Nearby d n i j m) (nn : 0 ≤ y) (bound : ∀ t < n, ‖eval (t:ℂ) p‖ ≤ y) :
    ‖eval (↑(j*m:ℕ):ℂ) p - eval (i:ℂ) p‖ ≤ y/(2*d) := by
  have hd : 0 < d := by omega
  obtain ⟨z,x,lo,hi',act,fit⟩ := frame hd hm hi close
  let Q : ℂ[X] := p.comp (C (i:ℂ)+C z*X)
  have size : Q.natDegree < d := by
    refine natDegree_comp_le.trans_lt (lt_of_le_of_lt ?_ deg)
    have h : (C (i:ℂ) + C z * X).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
    exact (Nat.mul_le_mul_left p.natDegree h).trans (Nat.mul_one _).le
  have ok : ∀ t < d, ‖eval (node t) Q‖ ≤ y := by
    intro t ht
    obtain ⟨l,hl,e⟩ := fit t ht
    simpa only [Q,eval_comp,eval_add,eval_C,eval_mul,eval_X,← e] using bound l hl
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have cap := hi'.trans ((div_le_iff₀ (by positivity)).mpr (by linarith : (1:ℝ) ≤ 1*(16*d)))
  have e := sampled size lo cap nn ok
  simp only [Q,eval_comp,eval_add,eval_C,eval_mul,eval_X,mul_zero,add_zero,← act] at e
  refine e.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi' (by norm_num : (0:ℝ) ≤ 8)) nn).trans_eq ?_)
  ring

end Sampling

end
end LocalXII
