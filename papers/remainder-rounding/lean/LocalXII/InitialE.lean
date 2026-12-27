import LocalXII.AdmissibleE
import LocalXII.Protect
import LocalXII.Frame
import Arithmetic.BinaryLift
import F167.Reversal

namespace LocalXII
open Polynomial Finset Arithmetic
noncomputable section

namespace Spec

variable {n k D : ℕ} {P : ℤ[X]} {mode : Option ℤ}

theorem binary_frame (hn : 0 < n) (hp : P.Monic) (hr : P.reverse = C ((-1:ℤ)^k) * P)
    (div : P.map modTwo ∣ ones Two n) (even : Even n) (sg : RightSign mode k) :
    ∃ H, Frame n mode H 0 ∧ P ∣ H := by
  obtain ⟨Q,hq⟩ := div
  obtain ⟨hz,hd⟩ := ones_exact Two hn
  rw [hq] at hz hd
  rw [natDegree_mul (hp.map modTwo).ne_zero (right_ne_zero_of_mul hz),hp.natDegree_map] at hd
  obtain ⟨W,hw,he,hb⟩ := binary_rep_exact Q (l := n-1-P.natDegree) (by omega)
  have bin : (P*W).map modTwo = ones Two n := by rw [Polynomial.map_mul,he,hq]
  have low : (P*W).natDegree < n := (natDegree_mul_le).trans_lt (by omega)
  have symm : Mirror n k (P*W).coeff := by
    apply (turn_fixed_iff hn (by omega)).mp
    rw [turn_mul hr (by omega) hw,binary_palindrome hp hr (by omega) hw hb bin]
  refine ⟨P*W,Frame.of_pair low (by simpa) ?_ ?_,dvd_mul_right _ _⟩
  · intro j hj
    have e : modTwo ((P*W).coeff j - 1) = 0 := by
      rw [_root_.map_sub,map_one,← coeff_map,bin,← word_const,word_coeff _ hj,sub_self]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp e
  · cases mode with
    | none => trivial
    | some σ =>
      rw [sg σ rfl]
      exact ⟨neg_one_pow_eq_or ℤ k,even,symm,fun _ _ => by simp⟩

theorem initial (hn : 0 < n) (hk : 0 < k) (cond : k < T n)
    (hd : 1 ≤ D) (sg : RightSign mode k) :
    ∃ H, Frame n mode H 0 ∧ layers D (b n k) ∣ H := by
  have rev := F167.layers_reverse hd (b n k)
  rw [b_one] at rev
  exact binary_frame hn (layers_monic _ _) rev (binary_target D hn hk cond) (even_n hk cond) sg

end Spec

end
end LocalXII
