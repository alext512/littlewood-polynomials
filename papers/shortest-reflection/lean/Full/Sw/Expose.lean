import Sw.Residue

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Symmetry

variable {d D b h : ℕ} {a : Seq ℂ} {F : ℤ[X]}

theorem op_phi (A : ℤ[X]) (kill : act (phi d) a = 0) : act (phi d) (act A a) = 0 := by
  rw [act_swap,kill,act_nil]

theorem expose (hd : 0 < d) (pd : 0 < D) (charge : Pays d F D)
    (kill : act (phi d) (act (phi d ^ b) (act F a)) = 0)
    (hit : act (phi d ^ b) (act F a) ≠ 0)
    (whole : Integral (act (phi d ^ b) (act F a))) :
    ∃ v : Seq ℂ, act (phi d) v = 0 ∧ v ≠ 0 ∧ Integral v ∧
      ∀ h : ℕ, act F (act (C (D:ℤ)) (act (delta (h*d)^b) a) - act (C ((h^b:ℕ):ℤ)) v) = 0 := by
  obtain ⟨R,eq,B,pb,pay⟩ := split_delta hd
  obtain ⟨T,ht⟩ := charge
  let y := act (delta d^b) (act F a)
  have change_y : y = act (R^b) (act (phi d^b) (act F a)) := by
    unfold y; rw [eq,mul_pow,act_mul]
  have ky : act (phi d) y = 0 := by rw [change_y]; exact op_phi _ kill
  have ny : y ≠ 0 := by
    rw [change_y]
    exact keep_paying kill hit (pow_pos pb b) (pay.pow b)
  have iy : Integral y := by rw [change_y]; exact whole.op _
  refine ⟨act T y,op_phi _ ky,preserve ky ny pd ht,iy.op _,?_⟩
  intro h
  have g : act (delta (h*d)^b) (act F a) = act (C ((h^b:ℕ):ℤ)) y := by
    funext j
    rw [act_C,Int.cast_natCast,Nat.cast_pow]
    exact long_difference (period ky) h j
  rw [act_minus,act_swap F (C _),act_swap F (delta _ ^ b),g,
    act_swap F (C _),residue ky ht,act_swap (C (D:ℤ)) (C _),sub_self]

end
end Shortest.Frequency
