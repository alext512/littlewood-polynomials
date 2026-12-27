import LocalXII.Cuts
import Arithmetic.Grade

namespace LocalXII
open Polynomial Finset SignReserve
noncomputable section

variable {R S : Type} [CommRing R] [CommRing S] {n : ℕ} {mode : Option ℤ}
    {P Q : R[X]}

/-- The unfolded correction. For a prescribed sign use both it and its signed
reflection. This operation is linear and uses no division on integral data. -/
def mix (n : ℕ) (P : R[X]) : Option ℤ → R[X]
  | none => P
  | some σ => P + C (σ:R) * reflect (n-1) P

def half : Option ℤ → ℝ
  | none => 1
  | some _ => 1/2

def copies : Option ℤ → ℂ
  | none => 1
  | some _ => 2

def law (n : ℕ) (P : R[X]) (mode : Option ℤ) :=
  ∀ σ, mode = some σ → C (σ:R) * reflect (n-1) P = P

theorem mix_sub (n : ℕ) (P Q : R[X]) (mode : Option ℤ) :
    mix n (P-Q) mode = mix n P mode - mix n Q mode := by
  cases mode with
  | none => rfl
  | some σ => simp only [mix,reflect_sub]; ring

theorem mix_map (n : ℕ) (P : R[X]) (f : R →+* S) (mode : Option ℤ) :
    (mix n P mode).map f = mix n (P.map f) mode := by
  cases mode with
  | none => rfl
  | some σ =>
    rw [mix,Polynomial.map_add,Polynomial.map_mul,map_C,_root_.map_intCast,← reflect_map,mix]

theorem mix_scale (n : ℕ) (P : R[X]) (a : R) (mode : Option ℤ) :
    mix n (C a * P) mode = C a * mix n P mode := by
  cases mode with
  | none => rfl
  | some σ => rw [mix,mix,reflect_C_mul,mul_add,mul_left_comm _ (C a)]

theorem mix_two (n : ℕ) (P : ℤ[X]) (mode : Option ℤ) :
    mix n (2 * P) mode = 2 * mix n P mode := by
  simpa only [_root_.map_ofNat] using mix_scale n P 2 mode

theorem mix_deg (fit : P.natDegree < n) (mode : Option ℤ) :
    (mix n P mode).natDegree < n := by
  cases mode with
  | none => exact fit
  | some σ =>
    have he := Arithmetic.reflect_le (by omega : P.natDegree ≤ n-1)
    exact (natDegree_add_le _ _).trans_lt
      (max_lt fit (natDegree_C_mul_le _ _ |>.trans_lt (by omega)))

theorem law.plus (h : law n P mode) (h' : law n Q mode) : law n (P+Q) mode := by
  intro σ e
  rw [reflect_add,mul_add,h _ e,h' _ e]

theorem law.sub (h : law n P mode) (h' : law n Q mode) : law n (P-Q) mode := by
  intro σ e
  rw [reflect_sub,mul_sub,h _ e,h' _ e]

theorem law.map (h : law n P mode) (f : R →+* S) : law n (P.map f) mode := by
  intro σ e
  have hh := congrArg (Polynomial.map f) (h _ e)
  rw [Polynomial.map_mul,map_C,_root_.map_intCast,← reflect_map] at hh
  exact hh

theorem mix_fold (n : ℕ) (P : R[X]) (valid : ∀ σ, mode = some σ → Bit σ) :
    law n (mix n P mode) mode := by
  intro σ e
  have sq : (σ:R)*σ = 1 := by rw [← Int.cast_mul,(valid _ e).sq,Int.cast_one]
  rw [e,mix,reflect_add,reflect_C_mul,
    show reflect (n-1) (reflect (n-1) P) = P by ext; rw [coeff_reflect,coeff_reflect,revAt_invol],
    mul_add,← mul_assoc,← _root_.map_mul,sq,_root_.map_one,one_mul,add_comm]

theorem law.cancel {P : ℝ[X]} (h : law n P mode) :
    mix n (C (half mode)*P) mode = P := by
  rw [mix_scale]
  cases mode with
  | none => simp [mix,half]
  | some σ =>
    rw [mix,h _ rfl,half,← two_mul,← mul_assoc,
      show C (1/2:ℝ) * (2:ℝ[X]) = 1 by
        simpa only [_root_.map_mul,_root_.map_ofNat,_root_.map_one] using
          congrArg (C : ℝ →+* ℝ[X]) (by norm_num : (1/2:ℝ)*2 = 1),one_mul]

theorem law_iff (deg : P.natDegree < n) : law n P mode ↔
    ∀ σ, mode = some σ → Sym n (σ:R) P.coeff := by
  constructor
  · intro h σ e i hi
    have r := congrArg (fun Q : R[X] => Q.coeff (n-1-i)) (h _ e).symm
    dsimp only at r
    rw [coeff_C_mul,coeff_reflect,revAt_le (by omega),show n-1-(n-1-i) = i by omega] at r
    exact r
  · intro h σ e
    ext i
    rw [coeff_C_mul,coeff_reflect]
    by_cases hi : i < n
    · rw [revAt_le (by omega : i ≤ n-1)]
      simpa only [show n-1-(n-1-i) = i by omega] using
        (h σ e (n-1-i) (by omega)).symm
    rw [revAt_eq_self_of_lt (by omega),coeff_eq_zero_of_natDegree_lt (by omega),mul_zero]

end
end LocalXII
