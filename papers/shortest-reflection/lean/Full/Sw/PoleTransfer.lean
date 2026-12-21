import Sw.PoleSlope

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Poles
open Symmetry Spectrum

variable {L n k q d e p i j b t G D h : ℕ} {u v a : Seq ℂ}
  {m μ : ℕ → ℕ} {s : Finset ℕ} {z w : ℂ} {P Q : ℂ[X]} {A B F T : ℤ[X]} {H : ℝ}

def top (d b : ℕ) (F : ℤ[X]) (a : Seq ℂ) := act (phi d ^ b) (act F a)

theorem scalar (hd : 0 < d) (prim : IsPrimitiveRoot z d) (c : Repeats d v) (D : ℕ) :
    entry d (act (C (D:ℤ)) v) z = D * entry d v z := by
  rw [entry_op hd prim c,aeval_C]
  simp

theorem clear_entry (hd : 0 < d) (prim : IsPrimitiveRoot z d)
    (kv : act (phi d) v = 0) (kt : act (phi d) (top d b F a) = 0)
    (outside : aeval z F ≠ 0)
    (rel : act F (act (C (D:ℤ)) (act (delta d^b) a) - v) = 0) :
    entry d v z = (D:ℂ)*d*d^b * beta d b F (top d b F a) z := by
  obtain ⟨R,eq,_⟩ := split_delta hd
  have t := slope_id hd prim eq
  have s := slope_live hd prim
  have pc : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have nz := prim.ne_zero hd.ne'
  rw [act_minus,sub_eq_zero,act_swap F (C _),act_swap F (delta _^b),eq,mul_pow,act_mul] at rel
  have h := congrArg (fun w => entry d w z) rel
  change entry d (act (C (D:ℤ)) (act (R^b) (top d b F a))) z = entry d (act F v) z at h
  rw [scalar hd prim (period (op_phi _ kt)),entry_op hd prim (period kt),map_pow,
    entry_op hd prim (period kv)] at h
  have q := congrArg (fun x : ℂ => x*(z*slope d z)^b) h
  dsimp only at q
  have e : (aeval z F * entry d v z)*(z*slope d z)^b =
      D*d^b*entry d (top d b F a) z := by
    refine q.symm.trans ?_
    rw [show (D:ℂ)*((aeval z R)^b*entry d (top d b F a) z)*(z*slope d z)^b =
      D*(aeval z R*(z*slope d z))^b*entry d (top d b F a) z by rw [mul_pow]; ring,t]
  rw [beta,←mul_div_assoc,eq_div_iff (mul_ne_zero (mul_ne_zero pc (pow_ne_zero b (mul_ne_zero nz s))) outside)]
  linear_combination (d:ℂ)*e

end Poles

end
end Shortest.Frequency
