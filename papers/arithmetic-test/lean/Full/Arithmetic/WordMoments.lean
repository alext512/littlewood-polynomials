import Arithmetic.Alternating
import Arithmetic.Taylor

/-! Translate polynomial divisibility to power sums in the order-three
example. The binomial form will also be used in positive characteristic. -/
namespace Arithmetic.Examples
open Polynomial Finset
noncomputable section

def abscissa (n j : ℕ) : ℝ := 2*(j:ℝ)+1-n
def low (n : ℕ) (w : ℕ → ℝ) :=
  (∑ j ∈ range n, w j) = 0 ∧ (∑ j ∈ range n, w j*(j:ℝ)) = 0 ∧
    (∑ j ∈ range n, w j*(j:ℝ)^2) = 0

theorem hasse_one {R : Type} [CommRing R] (n r : ℕ) (w : ℕ → R) :
    eval 1 (hasseDeriv r (wordPoly R n w)) = ∑ j ∈ range n, w j*(j.choose r:R) := by
  simp only [wordPoly,map_sum,C_mul_X_pow_eq_monomial,hasseDeriv_monomial,
    eval_finset_sum,eval_monomial,one_pow,mul_one]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem binomial_iff {R : Type} [CommRing R] (n k : ℕ) (w : ℕ → R) :
    (X-1)^k ∣ wordPoly R n w ↔ ∀ r < k, ∑ j ∈ range n, w j*(j.choose r:R) = 0 := by
  simpa only [C_1,hasse_one] using (taylor_dvd_iff (b := k) (1:R) (wordPoly R n w))

theorem second_choose (j : ℕ) : (j.choose 2:ℝ) * 2 = (j:ℝ)^2-j := by
  have he := Obstruction.falling j 1
  norm_num [Nat.choose_one_right] at he
  have h : (j.choose 2:ℝ)*2 = j*((j:ℝ)-1) := by exact_mod_cast he
  rw [h]
  ring

theorem low_iff (n : ℕ) (w : ℕ → ℝ) : (X-1)^3 ∣ wordPoly ℝ n w ↔ low n w := by
  have hh : (∑ j ∈ range n, w j * (j.choose 2:ℝ)) * 2 =
      (∑ j ∈ range n, w j * (j:ℝ)^2) - ∑ j ∈ range n, w j * (j:ℝ) := by
    rw [sum_mul,← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    rw [mul_assoc,second_choose,mul_sub]
  rw [binomial_iff]
  constructor
  · intro h
    have h1 : (∑ j ∈ range n, w j*(j:ℝ)) = 0 := by simpa using h 1 (by decide)
    exact ⟨by simpa using h 0 (by decide),h1,by linarith [h 2 (by decide)]⟩
  · rintro ⟨h0,h1,h2⟩ r hr
    interval_cases r
    · simpa using h0
    · simpa using h1
    · linarith

theorem centered_iff (n : ℕ) (w : ℕ → ℝ) :
    low n w ↔ (∑ j ∈ range n, w j) = 0 ∧ (∑ j ∈ range n, w j * abscissa n j) = 0 ∧
      (∑ j ∈ range n, w j * (abscissa n j)^2) = 0 := by
  have h1 : (∑ j ∈ range n, w j * abscissa n j) =
      2 * (∑ j ∈ range n, w j*(j:ℝ)) + (1-(n:ℝ)) * ∑ j ∈ range n, w j := by
    rw [mul_sum,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by unfold abscissa; ring
  have h2 : (∑ j ∈ range n, w j * (abscissa n j)^2) =
      4 * (∑ j ∈ range n, w j*(j:ℝ)^2) + (4*(1-(n:ℝ))) * (∑ j ∈ range n, w j*(j:ℝ)) +
        (1-(n:ℝ))^2 * ∑ j ∈ range n, w j := by
    rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by unfold abscissa; ring
  rw [h1,h2,low]
  apply and_congr_right
  intro h
  rw [h,mul_zero,mul_zero,add_zero,add_zero]
  constructor
  · rintro ⟨he,hf⟩
    simp [he,hf]
  · rintro ⟨he,hf⟩
    have hg := (mul_eq_zero.mp he).resolve_left (by norm_num)
    rw [hg,mul_zero,add_zero] at hf
    exact ⟨hg,(mul_eq_zero.mp hf).resolve_left (by norm_num)⟩

end
end Arithmetic.Examples
