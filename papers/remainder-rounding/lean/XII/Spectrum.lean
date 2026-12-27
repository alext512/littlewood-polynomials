import XII.Cycles
import Arithmetic.Resultant

/-! Finite inversion with one periodic factor and arbitrary second factor. No period assumption on a tested word. -/
namespace XII
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

variable {n t d i : ℕ} {u w : ℕ → ℂ} {z : ℂ}

def testAt (n : ℕ) (u : ℕ → ℂ) (z : ℂ) := ∑ x ∈ range n, u x * z^x

theorem test_word (n : ℕ) (u : ℕ → ℂ) (z : ℂ) :
    eval z (wordPoly ℂ n u) = testAt n u z := by
  simp only [wordPoly,eval_finset_sum,eval_mul,eval_C,eval_pow,eval_X,testAt]

theorem test_int (n : ℕ) (f : ℕ → ℤ) (z : ℂ) :
    aeval z (wordPoly ℤ n f) = testAt n (fun i => (f i:ℂ)) z := by
  simp only [← eval_toC,word_map,test_word,toC,Function.comp_def,algebraMap_int_eq]
  rfl

theorem test_blocks (ht : 0 < t) (hu : Function.Periodic u t) (hn : t ∣ n) (hz : z^t = 1) :
    testAt n u z = (↑(n/t:ℕ):ℂ) * testAt t u z :=
  cycle_full (hu.mul (cycles_pow hz)) ht hn

theorem phase_period (hz : z^t = 1) (j : ℕ) : (z^j)^t = 1 := by
  rw [← pow_mul,mul_comm,pow_mul,hz,one_pow]

theorem expand_one (ht : 0 < t) (hz : IsPrimitiveRoot z t) (u : ℕ → ℂ) (hi : i < t) :
    (∑ j ∈ range t, testAt t u (z^j)⁻¹ * (z^j)^i) = (t:ℂ)*u i := by
  have hn := hz.ne_zero ht.ne'
  simp only [testAt,sum_mul]
  rw [sum_comm,sum_eq_single_of_mem i (mem_range.mpr hi)]
  · have hh (j : ℕ) : u i * ((z^j)⁻¹)^i * (z^j)^i = u i := by
      rw [mul_assoc,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ (pow_ne_zero _ hn)),mul_one]
    rw [show (∑ j ∈ range t, u i * ((z^j)⁻¹)^i * (z^j)^i) = ∑ _j ∈ range t, u i from
      sum_congr rfl fun j _ => hh j,sum_const,card_range,nsmul_eq_mul]
  intro x hx hne
  have he (j : ℕ) : u x * ((z^j)⁻¹)^x * (z^j)^i = u x * (z^i / z^x)^j := by
    rw [mul_assoc,inv_pow,mul_comm ((z^j)^x)⁻¹,← div_eq_mul_inv,div_pow,
      ← pow_mul,← pow_mul,← pow_mul,← pow_mul,mul_comm j i,mul_comm j x]
  have hp : (z^i/z^x)^t = 1 := by
    rw [div_pow,phase_period hz.pow_eq_one,phase_period hz.pow_eq_one,div_one]
  have hq : z^i/z^x ≠ 1 :=
    fun h => hne (hz.pow_inj hi (mem_range.mp hx) ((div_eq_one_iff_eq
      (pow_ne_zero _ hn)).mp h)).symm
  simp only [he,← mul_sum,cycle_geom hp dvd_rfl hq,mul_zero]

theorem expand_all (ht : 0 < t) (hz : IsPrimitiveRoot z t) (hu : Function.Periodic u t) (i : ℕ) :
    (∑ j ∈ range t, testAt t u (z^j)⁻¹ * (z^j)^i) = (t:ℂ)*u i := by
  have he := expand_one ht hz u (Nat.mod_lt i ht)
  rw [cycle_mod hu i] at he
  refine Eq.trans (sum_congr rfl ?_) he
  intro j _
  rw [show (z^j)^(i%t) = (z^j)^i from cycle_mod (cycles_pow (phase_period hz.pow_eq_one j)) i]

theorem test_pair (ht : 0 < t) (hu : Function.Periodic u t)
    (hh : ∀ z : ℂ, z^t = 1 → testAt t u z⁻¹ = 0 ∨ testAt n w z = 0) :
    ∑ i ∈ range n, u i * w i = 0 := by
  let z := Complex.exp (2 * Real.pi * Complex.I / t)
  have hz : IsPrimitiveRoot z t := Complex.isPrimitiveRoot_exp _ ht.ne'
  apply mul_left_cancel₀ (by exact_mod_cast ht.ne' : (t:ℂ) ≠ 0)
  rw [mul_zero,mul_sum]
  simp only [← mul_assoc,← expand_all ht hz hu,sum_mul]
  rw [sum_comm]
  apply sum_eq_zero
  intro j _
  have he (i : ℕ) : testAt t u (z^j)⁻¹ * (z^j)^i * w i =
      testAt t u (z^j)⁻¹ * (w i * (z^j)^i) := by ring
  simp only [he,← mul_sum]
  exact mul_eq_zero.mpr (hh _ (phase_period hz.pow_eq_one j))

structure Spectral (t : ℕ) (u : ℕ → ℂ) : Prop where
  positive : 0 < t
  periodic : Function.Periodic u t
  support : ∀ z : ℂ, z^t = 1 → ¬ IsPrimitiveRoot z t → testAt t u z = 0

theorem Spectral.pair (h : Spectral t u)
    (hh : ∀ z : ℂ, IsPrimitiveRoot z t → testAt n w z = 0) :
    ∑ i ∈ range n, u i * w i = 0 := by
  apply test_pair h.positive h.periodic
  intro z hz
  by_cases he : IsPrimitiveRoot z t
  · exact Or.inr (hh _ he)
  exact Or.inl (h.support _ (by rw [inv_pow,hz,inv_one])
    (fun hx => he (by simpa only [inv_inv] using hx.inv)))

theorem Spectral.orthogonal (h : Spectral t u) (ht : t ∣ n) (hd : d ∣ n)
    (hw : Function.Periodic w d) (he : ¬t ∣ d) :
    ∑ i ∈ range n, u i * w i = 0 :=
  h.pair fun _ hz => cycle_phase hw hz.pow_eq_one hd ht (fun hh => he (hz.dvd_of_pow_eq_one _ hh))

theorem Spectral.absent (h : Spectral t u) (ht : t ∣ n) (hd : d ∣ n)
    (hz : IsPrimitiveRoot z d) (he : d ≠ t) : testAt n u z = 0 := by
  by_cases hx : z^t = 1
  · rw [test_blocks h.positive h.periodic ht hx,h.support _ hx (fun hu => he (hz.unique hu)),mul_zero]
  exact cycle_phase h.periodic hz.pow_eq_one ht hd hx

end
end XII
