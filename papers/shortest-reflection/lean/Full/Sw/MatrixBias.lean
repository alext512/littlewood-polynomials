import Sw.Locate
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Smooth

variable {m n k i : ℕ} {s : Frame} {E : Finset ℕ}
    {g : E → ℕ → ℝ} {a : E → ℝ} {M : ℝ}

def adjust (g : E → ℕ → ℝ) : (E → ℝ) →ₗ[ℝ] (E → ℝ) where
  toFun x i := ∑ j : E, x j * g j i
  map_add' x y := by
    funext j
    simp [add_mul,sum_add_distrib]
  map_smul' c x := by
    funext i
    simp [mul_sum,mul_assoc]

theorem outside (p : 0 < n) (e : 2^299*E.card ≤ n)
    (q : ∀ i : E, Neutral s k n i (g i)) (S : Finset E)
    (o : ∀ j ∈ S, i ≠ (j:ℕ)) (b : 0 ≤ M) (l : ∀ j, |a j| ≤ M) :
    |∑ j ∈ S, a j*g j i| ≤ M/100000 := by
  have pn : (0:ℝ) < n := by exact_mod_cast p
  have h : S.card ≤ E.card := by simpa using card_le_univ S
  have small : (2:ℝ)^299*S.card ≤ n := by
    exact_mod_cast (Nat.mul_le_mul_left (2^299) h).trans e
  apply le_of_mul_le_mul_left _ pn
  calc
    _ ≤ (n:ℝ)*∑ j ∈ S, |a j*g j i| :=
      mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) pn.le
    _ ≤ ∑ _ ∈ S, M*(2:ℝ)^120 := by
      rw [mul_sum]
      apply sum_le_sum
      intro j hj
      rw [abs_mul,mul_left_comm]
      exact mul_le_mul (l j) ((q j).thin i (o j hj)) (by positivity) b
    _ ≤ (n:ℝ)*(M/100000) := by
      rw [sum_const,nsmul_eq_mul]
      have r : (S.card:ℝ)*2^120 ≤ n/100000 := by
        linarith [Nat.cast_nonneg (α:=ℝ) S.card]
      linarith [mul_le_mul_of_nonneg_right r b]

theorem stable (p : 0 < n) (e : 2^299*E.card ≤ n)
    (q : ∀ i : E, Neutral s k n i (g i)) (l : ∀ i, |adjust g a i| ≤ M) :
    ∀ x, |a x| ≤ 2*M := by
  intro x
  obtain ⟨i,_,hi⟩ := exists_max_image (univ : Finset E) (fun j => |a j|) ⟨x,mem_univ _⟩
  let S := (univ : Finset E).erase i
  have sub : ∀ j ∈ S, (i:ℕ) ≠ (j:ℕ) := by
    intro j hj eq
    exact (mem_erase.mp hj).1 (Subtype.ext eq.symm)
  have f := outside p e q S sub (abs_nonneg (a i)) (fun j => hi j (mem_univ _))
  have v : adjust g a i = a i + ∑ j ∈ S, a j*g j i := by
    change (∑ j : E, a j*g j i) = _
    rw [←add_sum_erase _ _ (mem_univ i),(q i).center,mul_one]
  have z : a i = adjust g a i - ∑ j ∈ S, a j*g j i := by rw [v,add_sub_cancel_right]
  have r := abs_sub (adjust g a i) (∑ j ∈ S, a j*g j i)
  rw [←z] at r
  exact (hi x (mem_univ _)).trans (by linarith [l i,abs_nonneg (a i)])

theorem solve (p : 0 < n) (e : 2^299*E.card ≤ n)
    (q : ∀ i : E, Neutral s k n i (g i)) (b : E → ℝ) (l : ∀ i, |b i| ≤ 2) :
    ∃ a : E → ℝ, adjust g a = b ∧ ∀ i, |a i| ≤ 4 := by
  have inj : Function.Injective (adjust g) := by
    intro x y he
    have z := stable (a:=x-y) (M:=0) p e q (by simp [map_sub,he])
    funext i
    have h := z i
    simp only [Pi.sub_apply,mul_zero,abs_nonpos_iff,sub_eq_zero] at h
    exact h
  obtain ⟨v,hv⟩ := LinearMap.surjective_of_injective inj b
  refine ⟨v,hv,?_⟩
  have z := stable (a:=v) (M:=2) p e q (by rwa [hv])
  rw [show (4:ℝ)=2*2 by norm_num]
  exact z

end Smooth

end
end Shortest.Frequency
