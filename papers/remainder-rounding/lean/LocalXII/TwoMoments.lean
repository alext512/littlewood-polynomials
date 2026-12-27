import LocalXII.LaneConclusion

namespace LocalXII
open Polynomial Finset SignReserve
noncomputable section

namespace Demo
open scoped Classical

namespace Tracks
open scoped Classical
variable {F : Finset ℕ} {n a t i N : ℕ} {p j k : ℤ} {z : ℤ → ℤ}

open Arithmetic
variable {P : Batch → ℕ}

theorem binomial_iff (n k : ℕ) (w : ℕ → ℤ) :
    (X-1)^k ∣ Obstruction.polynomial n w ↔
      ∀ r < k, ∑ i ∈ range n, w i * (i.choose r : ℤ) = 0 := by
  have e (r : ℕ) : eval 1 (hasseDeriv r (Obstruction.polynomial n w)) =
       ∑ i ∈ range n, w i * (i.choose r:ℤ) := by
    change eval 1 (hasseDeriv r (pack n w)) = _
    simp only [pack,map_sum,C_mul_X_pow_eq_monomial,hasseDeriv_monomial,
      eval_finset_sum,eval_monomial,one_pow,mul_one]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  simpa only [C_1,e] using (taylor_dvd_iff (b:=k) (1:ℤ) (Obstruction.polynomial n w))

theorem alt_lane : Lane (fun j => if j%2 = 0 then (1:ℤ) else -1) := by
  refine ⟨0,fun j k => ?_⟩
  simp only [show (j+2*k)%2=j%2 by omega,mul_zero,add_zero]

theorem four_read (p : Layout P) (f : F ⊆ range height) (sm : F.card ≤ 3)
    (out : Disjoint F (reserve P)) :
    let w := word P F
    (∑ j ∈ range height, w j) = 0 ∧
    (∑ j ∈ range height, w j * (j:ℤ)) = 0 ∧
    (∑ j ∈ range height, w j * (-1:ℤ)^(j%2)) = 0 ∧
    (∑ j ∈ range height, w j * (j.choose 2:ℤ)) ≠ 0 := by
  have ord := example_exact (signs _ _) (achieved p f sm out)
  have low := (binomial_iff height 2 (word P F)).mp ord.1
  refine ⟨by simpa using low 0 (by decide),by simpa using low 1 (by decide),?_,?_⟩
  · apply Eq.trans _ (corrected p f sm out alt_lane)
    apply sum_congr rfl
    intro i _
    by_cases q : i%2 = 0
    · simp [q,show (i:ℤ)%2=0 by omega]
    · simp [show i%2=1 by omega,show (i:ℤ)%2=1 by omega]
  · intro vanish
    apply ord.2
    apply (binomial_iff height 3 _).mpr
    intro r hr
    by_cases small : r < 2
    · exact low _ small
    · rwa [show r=2 by omega]

theorem unchanged (i : ℕ) :
    (∑ j ∈ range 4, pattern (4*i+j) * ((4*i+j).choose 2:ℤ)) = 2 := by
  have p (j : ℕ) : pattern (4*i+j) = pattern j := by simp [pattern,Nat.add_mod]
  simp_rw [p]
  norm_num [Finset.sum_range_succ,pattern]
  have z (j : ℕ) : (j.choose 2:ℤ)*2 = (j:ℤ)^2-j := by
    have e := Obstruction.falling j 1
    norm_num at e
    linarith
  have a := z (4*i)
  have b := z (4*i+1)
  have c := z (4*i+2)
  have d := z (4*i+3)
  push_cast at a b c d
  linarith

end Tracks

end Demo

end
end LocalXII
