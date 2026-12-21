import Arithmetic.ProfileChoice

/-! Uniform polynomial envelopes for the finite product construction. -/
namespace Arithmetic.ContinuousTime
open Finset Legendre Polynomial
noncomputable section

variable {m n J k : ℕ} {s t : Finset ℕ} {G : ℤ[X]} {F : Profile}
  {ρ δ E U : ℝ} {r : Bool}

theorem order_bounds (hs : Roster m k s) :
    slopeBound k ≤ 54*(m:ℝ)^6 ∧ bound k ≤ 6*(m:ℝ)^6 ∧ quadCost k ≤ 222*(m:ℝ)^6 := by
  have hm := hs.room.1
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hk : (k:ℝ) ≤ 2*(m:ℝ)^2 := by exact_mod_cast hs.bound.trans (cap_upper (by omega))
  have hk' : (k:ℝ)+1 ≤ 3*(m:ℝ)^2 := by linarith [one_le_pow₀ hm' (n := 2)]
  have hs' : slopeBound k ≤ 54*(m:ℝ)^6 := by
    unfold slopeBound
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hk' 3)
      (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)
  have hb : bound k ≤ 6*(m:ℝ)^6 := by
    unfold bound
    linarith [pow_le_pow_right₀ hm' (show 2 ≤ 6 by decide)]
  exact ⟨hs',hb,by unfold quadCost; linarith⟩

theorem pair_bound (hs : Roster m k s) (t : Finset ℕ) (n J : ℕ) :
    pairCost n J k (s \ t) ≤ 240*(m:ℝ)^26*J/n := by
  have hm := hs.room.1
  have hsub : s \ t ⊆ s := sdiff_subset
  have hd := schedule_size (by omega : 1 ≤ m) (count_subset hs hsub)
    (fun p hp => extra_le hm hs.room.2.1 hs.bound (hs.sub (hsub hp)))
  have hd' : ((Residues.schedule (s \ t)).sum:ℝ) ≤ 2*(m:ℝ)^20 := by exact_mod_cast hd
  obtain ⟨ha,hb,_⟩ := order_bounds hs
  rw [pairCost,shiftCost,Nat.cast_mul]
  have hw : 2*(slopeBound k+bound k) ≤ 120*(m:ℝ)^6 := by linarith
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (mul_le_mul hw (mul_le_mul_of_nonneg_right hd' (Nat.cast_nonneg J)) (by positivity)
    (by positivity)).trans_eq (by ring)

def gridCost (m J n : ℕ) := (m:ℝ)^27*J/n

theorem full_bound (hs : Roster m k s) (hm' : 32768 ≤ m) (n J : ℕ) (t : Finset ℕ) (E : ℝ) :
    fullCost n J k (s \ t) E ≤ E + gridCost m J n := by
  have hm : (32768:ℝ) ≤ m := by exact_mod_cast hm'
  have hm1 : (1:ℝ) ≤ m := by linarith
  have hs' := pair_bound hs t n J
  have hb := (order_bounds hs).2.2
  have h0 := one_le_pow₀ hm1 (n := 26)
  have h1 := pow_le_pow_right₀ hm1 (show 6 ≤ 26 by decide)
  unfold fullCost gridCost
  rw [add_assoc E]
  apply add_le_add_left
  apply le_trans (add_le_add (add_le_add_right hs' _) le_rfl)
  rw [div_right_comm (J:ℝ) (n:ℝ),← add_div,← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [mul_comm (J:ℝ),show (J:ℝ)/2 = (1/2)*J by ring,← add_mul,← add_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  linarith only [hb,h0,h1,mul_le_mul_of_nonneg_right hm (pow_nonneg (Nat.cast_nonneg (α:=ℝ) m) 26)]

theorem grid_bound (hs : Roster m k s) (hm' : 32768 ≤ m) (n J : ℕ) :
    J * quadCost k / n ≤ gridCost m J n := by
  have hm : (32768:ℝ) ≤ m := by exact_mod_cast hm'
  have hm1 : (1:ℝ) ≤ m := by linarith
  have hb := (order_bounds hs).2.2
  have h1 := pow_le_pow_right₀ hm1 (show 6 ≤ 26 by decide)
  unfold gridCost
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [mul_comm (J:ℝ)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  linarith only [hb,h1,mul_le_mul_of_nonneg_right hm (pow_nonneg (Nat.cast_nonneg (α:=ℝ) m) 26),
    pow_nonneg (Nat.cast_nonneg (α:=ℝ) m) 26]

def headroom (m n J : ℕ) (δ ρ d : ℝ) :=
  δ + 336*(m:ℝ)^10*(2*gridCost m J n + scale m ^ 52 * d ^ 2) ≤ ρ/2

theorem restore_bound {L : ℕ} {d : ℝ}
    (hm : Regular m) (hm' : 32768 ≤ m) (hn : InBlock m n) (hn' : m^36 ≤ n)
    (hs : Roster m k s) (hc : Cut s t L) (hL : 0 < L)
    (hLJ : L ≤ J) (hJn : J ≤ n)
    (hr : 0 < ρ) (hr' : ρ ≤ 1) (hb : Bounded L F (1-ρ))
    (ha : Admissible n r (orderPoly m k) (listPoly t) G)
    (hf : Approximation m n k L t G F E) (he : 0 ≤ E)
    (hup : E ≤ J * quadCost k / n + scale m ^ 52 * d ^ 2)
    (hu : Affordable k n s t U) (hslot : 2*allowance m U ≤ slack L F)
    (hcost : headroom m n J δ ρ d) :
    ∃ H, Feasible n r (orderPoly m k) (listPoly s) H (1-δ) := by
  have hc' : gridCost m L n ≤ gridCost m J n := by
    unfold gridCost
    gcongr
  have h : fullCost n L k (s \ t) E ≤ 2*gridCost m J n + scale m ^ 52 * d ^ 2 := by
    linarith only [full_bound hs hm' n L t E,grid_bound hs hm' n J,hup,hc']
  obtain ⟨g,hg,_,hz,hg'⟩ := choose_local hs hn hc ha
  obtain ⟨H,hH,_⟩ := from_local_profiles hm hm' hn hn' hs hc hL (hLJ.trans hJn) hr hr' hb
    ha hf he hg hz (hg'.trans ((affordable hs hu).trans (by linarith only [hslot])))
    ((add_le_add_left (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 336*(m:ℝ)^10)) δ).trans hcost)
  exact ⟨H,hH⟩

end
end Arithmetic.ContinuousTime
