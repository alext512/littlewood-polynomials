import Arithmetic.Action

/-! Local recurrences are exactly vanishing on multiples of a modulus.
The assertion only tests indices whose whole support fits in the grid. -/
namespace Arithmetic
open Finset Polynomial
noncomputable section

variable {R : Type} [CommRing R] {n i k : ℕ} {P Q : R[X]} {u v : ℕ → R}

def Recurs (n : ℕ) (P : R[X]) (u : ℕ → R) : Prop :=
  ∀ i, i + P.natDegree < n → drive P u i = 0

def Vanishes (n : ℕ) (P : R[X]) (u : ℕ → R) : Prop :=
  ∀ Q : R[X], Q.natDegree < n → P ∣ Q → drive Q u 0 = 0

theorem Recurs.congr (hu : Recurs n P u) (h : ∀ i < n, u i = v i) : Recurs n P v := by
  intro i hi
  rw [← hu i hi]
  exact drive_congr fun j hj => (h _ (by omega)).symm

theorem Recurs.add (hu : Recurs n P u) (hv : Recurs n P v) : Recurs n P (u+v) := by
  intro i hi
  rw [map_add,Pi.add_apply,hu _ hi,hv _ hi,zero_add]

theorem Recurs.vanishes [IsDomain R] (hu : Recurs n P u) : Vanishes n P u := by
  intro Q hQ hd
  by_cases h0 : Q = 0
  · rw [h0,drive,_root_.map_zero]; rfl
  obtain ⟨A,rfl⟩ := hd
  rw [natDegree_mul (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0)] at hQ
  rw [mul_comm,drive_mul,drive_range _ _ _ (Nat.lt_succ_self _)]
  apply sum_eq_zero
  intro i hi
  have := mem_range.mp hi
  rw [hu _ (by omega),mul_zero]

theorem Vanishes.recurs [Nontrivial R] (h : Vanishes n P u) : Recurs n P u := by
  intro i hi
  have he : (X^i * P).natDegree < n :=
    natDegree_mul_le.trans_lt (by rwa [natDegree_X_pow])
  have e := h _ he (dvd_mul_left P _)
  rwa [drive_mul,drive_Xpow,zero_add] at e

theorem Recurs.of_dvd [IsDomain R] (h : Recurs n P u) (hd : P ∣ Q) :
    Recurs n Q u :=
  Vanishes.recurs fun A ha hA => h.vanishes A ha (hd.trans hA)

def reflectSeq (n k : ℕ) (u : ℕ → R) : ℕ → R := fun i => (-1:R)^k * u (n-1-i)

theorem drive_turn (k : ℕ) (hQ : Q.natDegree < n) (u : ℕ → R) :
    drive (turn k (n-1) Q) u 0 = drive Q (reflectSeq n k u) 0 := by
  have ht := turn_le k (show Q.natDegree ≤ n-1 by omega)
  rw [drive_range _ _ _ (show (turn k (n-1) Q).natDegree < n by omega),
    drive_range _ _ _ hQ,← sum_range_reflect]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  rw [turn_coeff,revAt_le (by omega),show n-1-(n-1-i) = i by omega]
  simp only [zero_add,reflectSeq]
  ring

theorem Recurs.reflect [IsDomain R] (h : Recurs n P u)
    (hp : P.reverse = C ((-1:R)^k) * P) :
    Recurs n P (reflectSeq n k u) := by
  apply Vanishes.recurs
  intro Q hQ hd
  rw [← drive_turn k hQ]
  have ht := turn_le k (show Q.natDegree ≤ n-1 by omega)
  apply h.vanishes _ (by omega)
  by_cases h0 : Q = 0
  · simp [turn,h0]
  obtain ⟨A,rfl⟩ := hd
  rw [natDegree_mul (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0)] at hQ
  rw [turn_mul hp (by omega) (by omega)]
  exact dvd_mul_right _ _

end
end Arithmetic
