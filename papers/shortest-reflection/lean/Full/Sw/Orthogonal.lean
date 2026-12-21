import Sw.Root

namespace Shortest.Edge
open Polynomial Finset Rays
open scoped ComplexConjugate
noncomputable section

variable {p i j : ℕ} {z : ℂ}

theorem folded {w : ℂ} (hp : 0 < p) (e : w^p = 1) (F : ℤ[X]) :
    aeval w F = ∑ i ∈ range p, (slot p i F:ℂ)*w^i := by
  obtain ⟨G,hG⟩ := cycle_remainder hp F
  apply_fun aeval w at hG
  rw [map_sub,map_mul,map_sub,map_one,map_pow,aeval_X,e,sub_self,zero_mul,sub_eq_zero] at hG
  rw [hG,map_sum]
  exact sum_congr rfl fun i _ => by rw [map_mul,map_pow,aeval_X,aeval_C]; rfl

theorem mod_shift (hi : i < p) (hj : j < p) :
    (i + (p-j)) % p = 0 ↔ i=j := by
  rcases le_or_gt j i with h|h
  · rw [show i+(p-j)=(i-j)+p by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega : i-j < p)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega : i+(p-j) < p)]
    omega

theorem pow_conj (hz : IsPrimitiveRoot z p) (hj : j < p) (a : ℕ) :
    conj ((z^a)^j) = (z^a)^(p-j) := by
  have pos : p ≠ 0 := by omega
  apply mul_left_cancel₀ (pow_ne_zero j (pow_ne_zero a (hz.ne_zero pos)))
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_pow,norm_pow,hz.norm'_eq_one pos,
    one_pow,one_pow,one_pow,Complex.ofReal_one,←pow_add,Nat.add_sub_of_le hj.le,←pow_mul,
    Nat.mul_comm,pow_mul,hz.pow_eq_one,one_pow]

theorem orthogonal (hz : IsPrimitiveRoot z p) (hi : i < p) (hj : j < p) :
    ∑ a ∈ range p, (z^a)^i * conj ((z^a)^j) = if i=j then (p:ℂ) else 0 := by
  simp only [pow_conj hz hj,←pow_add,full hz,mod_shift hi hj]

theorem component (hz : IsPrimitiveRoot z p) (hi : i < p) (hj : j < p) (b c : ℤ) :
    ∑ a ∈ range p, (b:ℂ)*(z^a)^i * conj ((c:ℂ)*(z^a)^j) =
      if i=j then (p:ℂ)*b*c else 0 := by
  have term (a : ℕ) : (b:ℂ)*(z^a)^i * conj ((c:ℂ)*(z^a)^j) =
      (b:ℂ)*c*((z^a)^i * conj ((z^a)^j)) := by
    rw [map_mul,map_intCast]; ring
  simp only [term,←mul_sum,orthogonal hz hi hj]
  split <;> ring

end
end Shortest.Edge
