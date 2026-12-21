import Sw.PoleBound

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Poles
open Symmetry Spectrum

variable {L n k q d e p i j b t G D h : ℕ} {u v a : Seq ℂ}
  {m μ : ℕ → ℕ} {s : Finset ℕ} {z w : ℂ} {P Q : ℂ[X]} {A B F T : ℤ[X]} {H : ℝ}

theorem rescale (hd : 0 < d) (hp : 0 < h) (pn : 0 < n) (pos : 0 ≤ H)
    (step : n ≤ 3*max 1 b*d*h) {c : ℝ} (f : ((h:ℝ)*d)^b * c ≤ 2^b*H) :
    c ≤ H*(6*((max 1 b:ℕ):ℝ)/n)^b := by
  have t : 2 / ((h:ℝ)*d) ≤ 6*((max 1 b:ℕ):ℝ)/n := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have r : (n:ℝ) ≤ 3*((max 1 b:ℕ):ℝ)*d*h := by exact_mod_cast step
    linarith only [r]
  apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) t b) pos)
  rw [div_pow,←mul_div_assoc,le_div_iff₀ (by positivity),mul_comm c,mul_comm H]
  exact f

def leading (d b : ℕ) (s : Finset ℕ) (μ : ℕ → ℕ) (a : Seq ℂ) (z : ℂ) :=
  beta d b (fieldP s μ) (top d b (fieldP s μ) a) z

theorem upper (r : Neighbor.Grid L k q n G a μ)
    (hd : d ∈ orders L) (prim : IsPrimitiveRoot z d) (live : base k q d < μ d) :
    ‖leading d (μ d-1) ((orders L).erase d) μ a z‖ ≤
      ((2:ℝ)^G)⁻¹*(6*((max 1 (μ d-1):ℕ):ℝ)/n)^(μ d-1) := by
  have hs : ∀ i ∈ (orders L).erase d, 0 < i ∧ i ≠ d :=
    fun i hi => ⟨(orders_mem.mp (mem_erase.mp hi).2).1,(mem_erase.mp hi).1⟩
  have pd := (orders_mem.mp hd).1
  have pl := pd.trans_le (orders_mem.mp hd).2
  obtain ⟨kill,hit,whole⟩ := r.tight.drop hd live r.ic
  obtain ⟨h,hp,step,len⟩ := stride hd r.tight.1.upper r.wide
    (le_trans (Nat.sub_le (μ d) 1) (r.tight.1.upper d hd))
  exact rescale pd hp (lt_of_lt_of_le (by positivity) r.wide) (by positivity) step
    (sampled pd prim hs kill hit whole r.size len)

end Poles

end
end Shortest.Frequency
