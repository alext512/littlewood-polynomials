import SignReserve.Gcd
import Mathlib.Data.Real.Archimedean

namespace SignReserve
open Finset Polynomial
noncomputable section

def W (d : ℕ) := 4 * (d+1)^2
def loss (d w : ℕ) := (d+2)*w
def slack (d : ℕ) := 4*(d+1)^3
def bound (d w : ℕ) := loss d w + slack d

section Pack
variable {R : Type} [CommRing R] {w : ℕ}

def pack (w : ℕ) (f : ℕ → R) : R[X] := ∑ i ∈ range w, C (f i) * X^i

theorem pack_coeff (f : ℕ → R) {i : ℕ} (hi : i < w) : (pack w f).coeff i = f i := by
  simp [pack,finset_sum_coeff,coeff_C_mul_X_pow,hi]

theorem pack_back {P : R[X]} (deg : P.natDegree < w) : pack w P.coeff = P := by
  rw [pack]
  simp only [C_mul_X_pow_eq_monomial]
  exact (P.as_sum_range' w deg).symm

theorem small_sum {ι : Type} {s : Finset ι} {f : ι → R[X]}
    (pos : 0 < w) (h : ∀ i ∈ s, (f i).natDegree < w) :
    (∑ i ∈ s, f i).natDegree < w := by
  have b : (∑ i ∈ s, f i).natDegree ≤ w-1 :=
    natDegree_sum_le_of_forall_le s f (by intro i hi; have := h i hi; omega)
  omega

theorem pack_width (pos : 0 < w) (f : ℕ → R) : (pack w f).natDegree < w := by
  apply small_sum pos
  intro i hi
  exact lt_of_le_of_lt (natDegree_C_mul_le _ _) ((natDegree_X_pow_le i).trans_lt (mem_range.mp hi))

theorem sub_small {P Q : R[X]} (a : P.natDegree < w) (b : Q.natDegree < w) :
    (P-Q).natDegree < w := (natDegree_sub_le _ _).trans_lt (max_lt a b)

theorem add_small {P Q : R[X]} (a : P.natDegree < w) (b : Q.natDegree < w) :
    (P+Q).natDegree < w := (natDegree_add_le _ _).trans_lt (max_lt a b)

theorem shift_pack (a s w : ℕ) (f : ℕ → R) :
    X^(a*s) * expand R s (pack w f) =
    ∑ i ∈ range w, C (f i) * X^((a+i)*s) := by
  rw [pack,_root_.map_sum,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [_root_.map_mul,_root_.map_pow,expand_C,expand_X,←pow_mul,add_mul,mul_comm i s,pow_add]
  ring

end Pack

theorem W_pos (d : ℕ) : 0 < W d := by unfold W; positivity

theorem W_big {d q : ℕ} (b : q ≤ 2*d) : (d+1)*q + d < W d := by
  unfold W
  nlinarith [Nat.mul_le_mul_left (d+1) b]

theorem lift_degree (K : Type) [Field K] [CharZero K] (P : ℤ[X]) :
    (lifts K P).natDegree = P.natDegree :=
  natDegree_map_eq_of_injective (f:=algebraMap ℤ K) (Int.cast_injective (α:=K)) _

theorem lift_coeff (K : Type) [Field K] (P : ℤ[X]) (k : ℕ) :
    (lifts K P).coeff k = (P.coeff k : K) := by
  rw [lifts,coeff_map]; rfl

variable {d : ℕ} {L G : ℤ[X]} {F : ℝ[X]}

/-- Express a relation within one window using only shifts that fit.
The single extra product absorbs all high multipliers. -/
theorem fitted {w : ℕ} (large : W d ≤ w) (h : Signed L d) (g : GcdOf L d G)
    (deg : F.natDegree < w) (dv : lifts ℝ G ∣ F) :
    ∃ (B : ℝ[X]) (A : ℕ → ℝ[X]), F = B * lifts ℝ L +
        ∑ i ∈ range (d+1), A i * expand ℝ (i+1) (lifts ℝ L) ∧
        B.natDegree + d < w ∧ ∀ i, (A i).natDegree < d := by
  obtain ⟨Q,hq⟩ := dv
  have cf := (g.bezout h ℝ).mul Q
  rw [mul_comm Q,←hq] at cf
  obtain ⟨P,hP⟩ := cf
  let l := lifts ℝ L
  have hd : l.natDegree = d := (lift_degree _ L).trans h.degree
  let A (i : ℕ) := P i % l
  have ha (i : ℕ) : (A i).natDegree < d := (natDegree_mod_lt (P i)
    (show l.natDegree ≠ 0 by rw [hd]; exact h.pos.ne')).trans_le hd.le
  let T i := expand ℝ (i+1) l
  let S := ∑ i ∈ range (d+1), A i * T i
  have hw : S.natDegree < w := by
    apply small_sum ((W_pos d).trans_le large)
    intro i hi
    have H := Nat.mul_le_mul_left d (show i+1 ≤ d+1 from mem_range.mp hi)
    apply lt_of_le_of_lt (natDegree_mul_le (p:=A i) (q:=T i))
    unfold T
    rw [natDegree_expand,hd]
    unfold W at large
    nlinarith [ha i]
  have sub : l ∣ F - S := by
    rw [hP]
    change l ∣ (∑ i ∈ range (d+1), P i * T i) - ∑ i ∈ range (d+1), A i * T i
    rw [← sum_sub_distrib]
    apply Finset.dvd_sum
    intro i _
    rw [← sub_mul]
    apply dvd_mul_of_dvd_left
    exact ⟨P i / l, sub_eq_of_eq_add' (EuclideanDomain.mod_add_div (P i) l).symm⟩
  obtain ⟨B,hB⟩ := sub
  refine ⟨B,A,?_,?_,ha⟩
  · rw [mul_comm B]
    exact sub_eq_iff_eq_add.mp hB
  · by_cases bn : B = 0
    · rw [bn,natDegree_zero,zero_add]
      unfold W at large
      nlinarith
    · have ht := sub_small deg hw
      rw [hB,natDegree_mul (lifts_ne ℝ h.ne) bn,hd,add_comm] at ht
      exact ht

end
end SignReserve
