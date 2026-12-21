import Sw.Smoothing

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

variable {d m p i j b t a k n r u e : ℕ} {F G : ℤ[X]} {y : Word} {v w : Tag} {s : Frame}

def Frame.pad (s : Frame) (r : ℕ) (v : Tag) :=
  layer v.1 (v.1^v.2) ^ (r+2*s.U) *
    ∏ w ∈ s.tests, layer (idx w) (idx v)^s.count w

def Frame.padding (s : Frame) (r : ℕ) := s.U*(r+2*s.U)+2*s.U^4+s.U

theorem layer_size (m p : ℕ) : (layer p m).natDegree ≤ m*p := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  rw [natDegree_X_pow]
  exact Nat.mul_le_mul_left m (mem_range.mp hi).le

theorem Frame.pad_average (hv : v ∈ s.tests) (r : ℕ) : Average (s.pad r v) :=
  ((Average.layer (Frame.member.mp hv).1.pos _).pow _).mul
    (Average.prod fun _ hw => (Average.layer (idx_pos hw) _).pow _)

theorem Frame.pad_size (hv : v ∈ s.tests) (r : ℕ) :
    (layer (idx v) 1 * s.pad r v).natDegree ≤ s.padding r := by
  have iv := (Frame.member.mp hv).2.1
  have p := layer_size (v.1^v.2) v.1
  rw [←pow_succ] at p
  have first := Nat.mul_le_mul_left (r+2*s.U) (p.trans iv)
  rw [Nat.mul_comm (r+2*s.U) s.U,←natDegree_pow] at first
  have other : (∏ w ∈ s.tests, layer (idx w) (idx v)^s.count w).natDegree ≤ 2*s.U^4 := by
    refine le_trans (natDegree_prod_le _ _) ?_
    calc
      _ ≤ ∑ _w ∈ s.tests, 2*s.U*(s.U*s.U) := by
        apply sum_le_sum
        intro w hw
        rw [natDegree_pow]
        have b := (Nat.le_mul_of_pos_left _ (Nat.totient_pos.mpr (idx_pos hw))).trans
          (Frame.margin hw)
        exact Nat.mul_le_mul b ((layer_size _ _).trans
          (Nat.mul_le_mul iv (Frame.member.mp hw).2.1))
      _ = s.tests.card*(2*s.U*(s.U*s.U)) := by rw [sum_const,smul_eq_mul]
      _ ≤ _ := le_trans (Nat.mul_le_mul_right _ s.card) (le_of_eq (by ring))
  have g : (layer (idx v) 1).natDegree ≤ s.U := (layer_width (idx_pos hv)).le.trans iv
  rw [Frame.padding,add_comm _ s.U]
  exact natDegree_mul_le.trans (Nat.add_le_add g (natDegree_mul_le.trans (Nat.add_le_add first other)))

theorem Frame.pad_zero (h : ZeroSum v.1 (v.1^v.2) y) (r : ℕ) (G : ℤ[X]) :
    (X-1)^r ∣ tint y (s.pad r v * G) := by
  have dv : layer v.1 (v.1^v.2)^r ∣ s.pad r v * G :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ (Nat.le_add_right ..)) _) _
  simpa only [phi,cyclotomic_one] using h.killed (one_dvd _) dv

theorem Frame.pad_other (hv : v ∈ s.tests) (hw : w ∈ s.tests)
    (ne : w ≠ v) (period : Wraps (idx v) y) (h : ZeroSum v.1 (v.1^v.2) y) (G : ℤ[X]) :
    factor w ^ s.count w ∣ tint y (s.pad r v * G) := by
  by_cases div : idx w ∣ idx v
  · have g := subcycle (Frame.member.mp hv).1 (rfl : idx v=v.1^(v.2+1))
      div (fun f => ne (s.unique hw hv f))
    have c := (Nat.le_mul_of_pos_left _ (Nat.totient_pos.mpr (idx_pos hw))).trans
      (Frame.margin hw)
    exact h.killed g (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (pow_dvd_pow _ (c.trans (Nat.le_add_left _ _))) _) _)
  · exact period.killed (idx_pos hv) (idx_pos hw) div (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (dvd_prod_of_mem (fun w => layer (idx w) (idx v)^s.count w) hw) _) _)

end
end Shortest.Frequency
