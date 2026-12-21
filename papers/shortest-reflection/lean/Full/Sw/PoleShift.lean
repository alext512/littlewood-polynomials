import Sw.PoleExtension

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Poles
open Symmetry Spectrum

variable {L n k q d e p i j b t G D h : ℕ} {u v a : Seq ℂ}
  {m μ : ℕ → ℕ} {s : Finset ℕ} {z w : ℂ} {P Q : ℂ[X]} {A B F T : ℤ[X]} {H : ℝ}


theorem shifted_order (a : ℂ) (hb : b < k) :
    act (delta 1 ^ k) (fun j => (a+(j:ℂ))^b) = 0 := by
  apply act_kill (pow_dvd_pow _ (show b+1 ≤ k from hb))
  clear hb
  induction b with
  | zero => funext j; simp [act_delta]
  | succ b ih =>
    let w : Seq ℂ := fun j => (a+(j:ℂ))^b
    have e : (fun j : ℕ => (a+(j:ℂ))^(b+1)) =
        a • w + (fun j : ℕ => (j:ℂ)*w j) := by
      funext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, w, pow_succ', add_mul]
    have f : act (delta 1^(b+1)) w = 0 := ih
    rw [e, act_plus, difference_next f, add_zero, ←agrees, map_smul, agrees, act_pow, f,
      act_nil, smul_zero]

def negativeWave (x : ℤ) (z : ℂ) (i : ℕ) : Seq ℂ :=
  fun j => ((x:ℂ)+(j:ℂ))^i * z^j

theorem negative_killed (x : ℤ) (hd : d ∈ s) (pd : 0 < d)
    (prim : IsPrimitiveRoot z d) (hi : i < μ d) :
    act (fieldP s μ) (negativeWave x z i) = 0 := by
  obtain ⟨P,hP⟩ := other_root (μ:=μ) hd pd prim
  rw [←agrees]
  change aeval jump (cast (fieldP s μ)) _ = _
  rw [hP,mul_comm,map_mul,Module.End.mul_apply,map_pow,←step]
  have e : (step z ^ μ d) (negativeWave x z i) = 0 := by
    funext j
    unfold negativeWave
    rw [step_wave (μ d) z (fun r => ((x:ℂ)+(r:ℂ))^i),shifted_order _ hi]
    simp
  rw [e,map_zero]

end Poles

end
end Shortest.Frequency
