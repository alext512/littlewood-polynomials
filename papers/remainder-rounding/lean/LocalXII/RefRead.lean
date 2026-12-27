import LocalXII.QueriesD
import LocalXII.MixKeep

namespace LocalXII
open Polynomial Finset Arithmetic
noncomputable section

namespace Compression
open scoped Classical
variable {n d s t i h j u Z R D : ℕ} {g : ℕ → ℕ} {z : ℂ}

open SignReserve
variable {K : Type} [CommRing K] {P Q : K[X]} {b : ℕ}

def clip (b : ℕ) (Q : K[X]) := pack b Q.coeff

theorem clip_add (b : ℕ) (P Q : K[X]) : clip b (P+Q) = clip b P + clip b Q := by
  ext i
  simp only [clip,site,coeff_add]
  split <;> simp

theorem clip_scale (b : ℕ) (a : K) (Q : K[X]) : clip b (C a * Q) = C a * clip b Q := by
  ext i
  simp only [clip,site,coeff_C_mul]
  split <;> simp

theorem clip_end (low : Q.natDegree < n) : clip n Q = Q := pack_back low

theorem clip_fit (hn : 0 < n) (le : b ≤ n) (Q : K[X]) : (clip b Q).natDegree < n := by
  rcases Nat.eq_zero_or_pos b with rfl|p
  · simpa [clip,pack]
  exact (pack_width p _).trans_le le

theorem clip_flip (fit : Q.natDegree < n) (le : b ≤ n) :
    clip b (reflect (n-1) Q) = reflect (n-1) (Q - clip (n-b) Q) := by
  ext i
  simp only [clip,site,coeff_reflect,coeff_sub]
  by_cases h : i < n
  · rw [revAt_le (by omega)]
    by_cases small : i < b
    · rw [if_pos small,if_neg (by omega : ¬n-1-i < n-b),sub_zero]
    · rw [if_neg small,if_pos (by omega : n-1-i < n-b),sub_self]
  rw [if_neg (by omega : ¬i < b),revAt_eq_self_of_lt (by omega : n-1 < i),
    if_neg (by omega : ¬i < n-b),coeff_eq_zero_of_natDegree_lt (by omega),sub_zero]

variable [IsDomain K]

def tail (P : K[X]) (n : ℕ) (q : K[X]) :=
  reflect (n-1) (q%ₘ P) %ₘ P

theorem reverse_mod (hp : P.Monic) (rc : P ∣ P.reverse) (fit : Q.natDegree < n) :
    tail P n Q = reflect (n-1) Q %ₘ P := by
  apply modByMonic_eq_of_dvd_sub hp
  rw [← reflect_sub]
  apply reflect_member ((natDegree_sub_le _ _).trans_lt
    (max_lt (natDegree_modByMonic_le_left.trans_lt fit) fit)) rc
  rw [modByMonic_eq_sub_mul_div Q hp,sub_right_comm,sub_self,zero_sub]
  exact dvd_neg.mpr (dvd_mul_right _ _)

def bothSides (P : K[X]) (n : ℕ) (mode : Option ℤ) (full first rest : K[X]) :=
  match mode with
  | none => first
  | some σ => (first + C (σ:K) * tail P n (full-rest))%ₘ P

omit [IsDomain K] in
theorem rem_scale (hp : P.Monic) (a : K) (Q : K[X]) :
    (C a * (Q%ₘ P))%ₘ P = (C a * Q)%ₘ P := by
  apply modByMonic_eq_of_dvd_sub hp
  rw [← mul_sub]
  apply dvd_mul_of_dvd_right
  rw [modByMonic_eq_sub_mul_div Q hp,sub_right_comm,sub_self,zero_sub]
  exact dvd_neg.mpr (dvd_mul_right _ _)

omit [IsDomain K] in
theorem twice_rem (hp : P.Monic) (Q : K[X]) : Q%ₘ P%ₘ P = Q%ₘ P := by
  apply modByMonic_eq_of_dvd_sub hp
  rw [modByMonic_eq_sub_mul_div Q hp,sub_right_comm,sub_self,zero_sub]
  exact dvd_neg.mpr (dvd_mul_right _ _)

theorem complement (hp : P.Monic) (rc : P ∣ P.reverse) (fit : Q.natDegree < n)
    (le : b ≤ n) (mode : Option ℤ) :
    bothSides P n mode (Q%ₘ P) (clip b Q %ₘ P) (clip (n-b) Q%ₘ P) =
    clip b (mix n Q mode)%ₘ P := by
  cases mode with
  | none => rfl
  | some σ =>
    have h := clip_fit ((Nat.zero_le _).trans_lt fit) (Nat.sub_le n b) Q
    have low := (natDegree_sub_le _ _).trans_lt (max_lt fit h)
    have eq : tail P n (Q%ₘ P - clip (n-b) Q%ₘ P) = tail P n (Q - clip (n-b) Q) := by
      rw [← sub_modByMonic,tail,tail,twice_rem hp]
    rw [bothSides,eq,reverse_mod hp rc low,mix,clip_add,clip_scale,clip_flip fit le,
      add_modByMonic _ _,twice_rem hp,rem_scale hp,← add_modByMonic _ _]

end Compression

end
end LocalXII
