import Symmetry.Scales
import Symmetry.Box

namespace Symmetry
open Finset

open Polynomial
noncomputable section

/-! Fix a period containing the required strides and only one
factor of 29, then enlarge its prime-to-29 part for the output test. -/

def strip (a : ℕ) := if 29 ∣ a then a/29 else a
def basic := ∏ i ∈ range 511, strip (i+1)
def enlarge (L : ℕ) := (L * (28:ℕ).factorial)^28

structure Base (L : ℕ) : Prop where
  pos : 0 < L
  size : L ≤ 2^4608
  cop : Nat.Coprime 29 L
  periods : ∀ i, 0 < i → i < 512 → i ∣ 29*L

theorem strip_spec {a : ℕ} (p : 0 < a) (h : a < 512) :
    0 < strip a ∧ strip a ≤ 512 ∧ Nat.Coprime 29 (strip a) ∧ a ∣ 29*strip a := by
  rw [(by decide : Nat.Prime 29).coprime_iff_not_dvd]
  unfold strip
  split
  · refine ⟨by omega,by omega,by omega,?_⟩
    rw [show 29*(a/29) = a by omega]
  · exact ⟨p,h.le,by assumption,dvd_mul_left _ _⟩

theorem basic_spec : Base basic := by
  have f (i : ℕ) (hi : i ∈ range 511) :=
    strip_spec (Nat.succ_pos i) (by have := mem_range.mp hi; omega : i+1 < 512)
  constructor
  · exact prod_pos fun i hi => (f i hi).1
  · have a : basic ≤ ∏ _ ∈ range 511, (512:ℕ) :=
      prod_le_prod (by intros; omega) (fun i hi => (f i hi).2.1)
    rw [prod_const,card_range] at a
    apply a.trans
    rw [show (512:ℕ) = 2^9 by decide, ← pow_mul]
    exact n_two_le (by decide)
  · unfold basic
    exact Nat.Coprime.prod_right (fun i hi => (f i hi).2.2.1)
  · rintro (_|i) p h
    · omega
    have e : i ∈ range 511 := mem_range.mpr (by omega)
    have d : strip (i+1) ∣ basic := dvd_prod_of_mem (fun j => strip (j+1)) e
    exact (f i e).2.2.2.trans (mul_dvd_mul dvd_rfl d)

theorem mod29 (a : ℕ) (p : Nat.Coprime 29 a) : a^28 % 29 = 1 := by
  have t : ∀ i : Fin 29, i.val ≠ 0 → i.val^28%29 = 1 := by decide
  rw [Nat.pow_mod]
  exact t ⟨a%29,Nat.mod_lt _ (by decide)⟩ (by
    change a%29 ≠ 0
    exact fun h => (by decide : Nat.Prime 29).coprime_iff_not_dvd.mp p
      (Nat.dvd_of_mod_eq_zero h))

namespace Base

variable {L : ℕ}

theorem generous (a : Base L) : enlarge L ≤ 2^133000 := by
  have u := a.size
  have v : (28:ℕ).factorial ≤ 2^140 := by decide
  unfold enlarge
  apply (Nat.pow_le_pow_left (Nat.mul_le_mul u v) 28).trans
  rw [← pow_add,← pow_mul]
  exact n_two_le (by decide)

theorem nonzero (a : Base L) : 0 < enlarge L :=
  pow_pos (Nat.mul_pos a.pos (Nat.factorial_pos _)) _

theorem residue (a : Base L) : enlarge L % 29 = 1 := by
  apply mod29
  exact a.cop.mul_right (by decide)

theorem divides (L : ℕ) : L ∣ enlarge L := by
  exact (dvd_mul_right L (28:ℕ).factorial).trans (dvd_pow_self _ (by decide : 28 ≠ 0))

theorem all_steps (L : ℕ) (i : ℕ) (p : 0 < i) (h : i < 29) : L*i ∣ enlarge L := by
  exact dvd_trans (mul_dvd_mul (dvd_refl L) (Nat.dvd_factorial p (by omega : i ≤ 28)))
    (dvd_pow_self _ (by decide : 28 ≠ 0))

end Base

end

end Symmetry
