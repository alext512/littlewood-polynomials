import Sw.CycleValue

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

variable {v : Tag} {s : Frame} {n k G r D R a b p j d : ℕ} {A S F P T : ℤ[X]}

theorem adjust_int (a p m : ℤ) (hp : 0 < p) (hm : 0 < m) (b : ℤ) :
    ∃ t : ℤ, |4*t*m-b| ≤ 8*m ∧ a+4*t*p ≠ 0 := by
  let t := b/(4*m)
  have he : b%(4*m)+4*m*t=b := Int.emod_add_ediv _ _
  have l := Int.emod_nonneg b (by omega : 4*m ≠ 0)
  have u := Int.emod_lt_of_pos b (by omega : 0 < 4*m)
  have w : 4*t*m = 4*m*t := by ring
  by_cases q : a+4*t*p=0
  · have x : 4*(t+1)*m = 4*t*m+4*m := by ring
    have y : a+4*(t+1)*p = a+4*t*p+4*p := by ring
    exact ⟨t+1,abs_le.mpr ⟨by omega,by omega⟩,by omega⟩
  exact ⟨t,abs_le.mpr ⟨by omega,by omega⟩,q⟩

def vary (s : Frame) (r : ℕ) (A : ℤ[X]) (t : ℤ) :=
  A+s.complete r*C (4*t)

theorem vary_clear (s : Frame) (r : ℕ) (A : ℤ[X]) (t : ℤ) :
    C (4:ℤ) ∣ vary s r A t - A := by
  rw [vary,add_sub_cancel_left,map_mul]
  exact dvd_mul_of_dvd_right (dvd_mul_right ..) _

theorem Parity.vary (a : Parity n A) (s : Frame) (r : ℕ) (t : ℤ) :
    Parity n (Shortest.Frequency.vary s r A t) := by
  rw [Parity,Shortest.Frequency.vary,add_sub_right_comm,map_mul]
  apply dvd_add a
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (_root_.map_dvd C (by decide : (2:ℤ) ∣ 4)) _) _

theorem vary_len (a : A.natDegree < n) (l : r+2*s.U^2 < n) (t : ℤ) :
    (vary s r A t).natDegree < n := by
  refine (natDegree_add_le ..).trans_lt (max_lt a (natDegree_mul_le.trans_lt ?_))
  rw [natDegree_C,add_zero]
  exact (s.degree r).trans_lt l

theorem vary_exact (h : (X-1)^r ∣ A) (s : Frame) (T : ℤ[X]) {m : ℤ} (hm : 0 < m) :
    ∃ t : ℤ, |4*t*m-T.eval 1| ≤ 8*m ∧ (X-1)^r ∣ vary s r A t ∧
        ¬(X-1)^(r+1) ∣ vary s r A t := by
  obtain ⟨B,hB⟩ := h
  obtain ⟨t,le,ne⟩ := adjust_int (B.eval 1) _ _ s.cycle_average.1 hm (T.eval 1)
  have q : vary s r A t = (X-1)^r*(B+s.cycle*C (4*t)) := by
    rw [vary,hB,Frame.complete]; ring
  refine ⟨t,le,⟨_,q⟩,fun dv => ne ?_⟩
  rw [q,pow_succ] at dv
  have n0 : ((X:ℤ[X])-1)^r ≠ 0 :=
    pow_ne_zero _ (by simpa using X_sub_C_ne_zero (1:ℤ))
  have g := dvd_iff_isRoot.mp ((mul_dvd_mul_iff_left n0).mp dv)
  rw [IsRoot.def,eval_add,eval_mul,eval_C,mul_comm (s.cycle.eval 1)] at g
  exact g

end
end Shortest.Frequency
