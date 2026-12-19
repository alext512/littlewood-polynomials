import Interpolation.Residue

namespace Interpolation
open Finset

open Polynomial

noncomputable section

/-! Join the local corrections. Adding a multiple of the product
of previous moduli leaves all previous evaluations unchanged. -/

variable {E : Finset ℕ}

def External (E : Finset ℕ) := ∀ p ∈ E, Nat.Prime p ∧ p ≠ 2

namespace Plan

variable (S : Plan)

def Good (E : Finset ℕ) (H : ℤ[X]) : Prop :=
  (2 : ℤ[X]) ∣ H - J S.n ∧ S.Q ∣ H ∧ ∀ p ∈ E, phi (S.q p) ∣ H - S.Y p

theorem join (ext : External E) {H : ℤ[X]} (div : S.Q ∣ H)
    (par : (2 : ℤ[X]) ∣ H - J S.n) :
    ∃ G : ℤ[X], ∀ p ∈ E, reduce (S.q p) (H + 2*S.Q*G) = reduce (S.q p) (S.Y p) := by
  induction E using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert p E hp ih =>
    have old : External E := fun l hl => ext l (mem_insert_of_mem hl)
    obtain ⟨a,b⟩ := ext p (mem_insert_self _ _)
    obtain ⟨U,hu⟩ := ih old
    obtain ⟨V,hv⟩ := S.correction a b div par
    let B := ∏ l ∈ E, phi (S.q l)
    have cop : IsCoprime (phi (S.q p)) B := by
      apply IsCoprime.prod_right
      intro l hl
      exact by_prime a (old l hl).1 (fun e => hp (e.symm ▸ hl))
    obtain ⟨s,t,bez⟩ := cop
    let G := U + t*B*(V-U)
    refine ⟨G,?_⟩
    intro l hl
    rcases mem_insert.mp hl with rfl|e
    · have h := congrArg (reduce (S.q l)) bez
      have zero := (vanishing (S.q l) _).mpr (dvd_refl _)
      rw [map_add,map_mul,zero,mul_zero,zero_add,map_one] at h
      have samep : reduce (S.q l) G = reduce (S.q l) V := by
        rw [show G = U+t*B*(V-U) by rfl,map_add,map_mul,h,one_mul,map_sub,add_sub_cancel]
      rw [map_add,map_mul,samep,← map_mul,← map_add]
      exact hv
    · have zero : reduce (S.q l) B = 0 := (vanishing (S.q l) _).mpr (dvd_prod_of_mem _ e)
      have samep : reduce (S.q l) G = reduce (S.q l) U := by
        rw [show G = U+t*B*(V-U) by rfl,map_add,map_mul,map_mul,zero,mul_zero,zero_mul,add_zero]
      rw [map_add,map_mul,samep,← map_mul,← map_add]
      exact hu l e

/-- All three conditions of (20) for one polynomial with integer coefficients. -/
theorem interpolate (ok : S.Fits) (ext : External E) :
    ∃ H, S.Good E H := by
  obtain ⟨H,d,p⟩ := S.lift ok
  obtain ⟨G,g⟩ := S.join ext d p
  refine ⟨H+2*S.Q*G,?_,dvd_add d (dvd_mul_of_dvd_left (dvd_mul_left _ _) _),?_⟩
  · rw [add_sub_right_comm]
    exact dvd_add p (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  · exact fun l hl => (same _ _ _).mp (g l hl)

theorem all_roots (ext : External E) {H} (good : S.Good E H)
    {R : Type*} [CommRing R] [IsDomain R] [CharZero R] (p : ℕ) (hp : p ∈ E)
    {z : R} (hz : IsPrimitiveRoot z (S.q p)) :
    H.eval₂ (Int.castRingHom R) z =
      (p : R)^S.exponent p * ∑ j ∈ range (S.n % S.q p), z^j := by
  rw [at_primitive (S.q_pos (ext p hp).1) hz (good.2.2 p hp)]
  change eval₂RingHom (Int.castRingHom R) z (S.Y p) = _
  simp [Y,J,map_mul,map_sum,map_pow]

end Plan
end

end Interpolation
