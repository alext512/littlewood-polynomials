import Sw.Bridge31

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Grid31 Sieve Reflection
set_option exponentiation.threshold 6000000

variable {h n i s ρ r : ℕ} {σ : ℤ} {z f : Word} {a b : Bool}

theorem signs_table (hp : 0 < h) (bound : h ≤ 22) :
    antiRate h % 2 = 1 ∧ antiRate h ≤ 29 ∧ palRate h % 2 = 0 := by
  have t : h=1 ∨ h=2 ∨ h=3 ∨ h=4 ∨ h=5 ∨ h=6 ∨ h=7 ∨ h=8 ∨ h=9 ∨ h=10 ∨ h=11 ∨ h=12 ∨ h=13 ∨ h=14 ∨ h=15 ∨ h=16 ∨ h=17 ∨ h=18 ∨ h=19 ∨ h=20 ∨ h=21 ∨ h=22 := by omega
  rcases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem step_next {d t : ℕ} (st : s < 31) (c : d%2=1 ∧ d ≤ 29 ∧ t%2=0)
    (e : s ≤ max d t) (f : ¬s ≤ if r%2 = 1 then d else t) :
    s ≤ (if (r+1)%2 = 1 then d else t) ∧ (r%2=s%2 →
      s+1 < 31 ∧ s+1 ≤ if (r+1)%2 = 1 then d else t) := by
  by_cases a : r%2=1
  · rw [if_pos a] at f
    rw [if_neg (by omega : ¬ (r+1)%2=1)]
    omega
  rw [if_neg a] at f
  rw [if_pos (by omega : (r+1)%2=1)]
  omega

theorem jumping {d t : ℕ} (q : 0 < s) (st : s < 31) (l : ρ < 29791)
    (c : d%2=1 ∧ d ≤ 29 ∧ t%2=0)
    (e : s ≤ max d t) (f : ¬s ≤ if wide_order s ρ % 2 = 1 then d else t) :
    ∃ b i, 0 < b ∧ b < 31 ∧ i < 29791 ∧ wide_order b i = wide_order s ρ+1 ∧
      b ≤ if wide_order b i % 2 = 1 then d else t := by
  have v := step_next st c e f
  by_cases last : ρ=29790
  · have u := v.2 (by unfold wide_order; omega)
    have w : wide_order (s+1) 0 = wide_order s ρ+1 := by unfold wide_order; omega
    exact ⟨s+1,0,by omega,u.1,by decide,w,by rw [w]; exact u.2⟩
  exact ⟨s,ρ+1,q,st,by omega,rfl,v.1⟩

theorem jump_flip (hp : 0 < h) (q : 0 < s) (st : s < 31) (l : ρ < 29791)
    (e : s ≤ freeScore h) (f : ¬s ≤ score h (wide_order s ρ) true) :
    ∃ t i, 0 < t ∧ t < 31 ∧ i < 29791 ∧ wide_order t i = wide_order s ρ+1 ∧
      t ≤ score h (wide_order t i) true := by
  unfold freeScore at e
  simp only [score,if_true] at f
  by_cases small : h ≤ 22
  · have c := signs_table hp small
    simp only [score, if_true]
    exact jumping q st l c e f
  simp only [antiRate,palRate,if_neg small,ite_self] at f
  omega

theorem free_at (h : ℕ) {r t : ℕ} (a : r ≤ t)
    (e : Reflection.Possible t true true (h*large)) : Flexible r (h*large) := by
  obtain ⟨p,f,sg,o,_,q⟩ := e
  exact ⟨p,f,sg,o.lower a,prescribed_either (q rfl)⟩

theorem free_criterion (hp : 0 < h) (q : 0 < s) (st : s < 31) (l : ρ < 29791)
    (x : GridLine h) :
    Flexible (wide_order s ρ) (h*large) ↔ s ≤ freeScore h := by
  refine ⟨free_needed q st l x,fun e => ?_⟩
  by_cases a : s ≤ score h (wide_order s ρ) true
  · exact free_at h le_rfl (feasible hp q st l x a)
  obtain ⟨t,i,p,b,u,v,g⟩ := jump_flip hp q st l e a
  exact free_at h (by omega) (feasible hp p b u x g)

end
end Shortest.Frequency
