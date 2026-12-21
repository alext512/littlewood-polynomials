import Arithmetic.Envelope

/-! Finite version of the sufficiency implication in §20. A single
average deficit pays for every missing component. The product table
need only approximate the kept objectives with the stated total error. -/
namespace Arithmetic
open Finset Polynomial
noncomputable section

def TableBound (T J : ℕ) (v : Table) (c : ℝ) :=
  ∀ i < T, ∀ j < J, |v i j| ≤ c

def Preserves (m k T J : ℕ) (s t : Finset ℕ) (u v : Table) (B : ℝ) :=
  ∀ Q : Amplitudes, Scaled m k s Q → value t Q T J u ≤ value t Q T J v + B

variable {m k n T J L : ℕ} {s t : Finset ℕ} {Q : Amplitudes} {u : ℕ → ℝ} {v : Table}
    {ρ δ E Z B a : ℝ} {G : ℤ[X]} {r : Bool}

theorem point_charge (z : ℂ) (hρ : 0 ≤ ρ) (ha : |a| ≤ 1-ρ) (hZ : 0 ≤ Z) :
    a * z.re + (1-|a|) * Z / 2 ≤ (1-ρ/2) * max ‖z‖ Z := by
  let W := max ‖z‖ Z
  have hw : 0 ≤ W := hZ.trans (le_max_right _ _)
  have he : a * z.re ≤ |a| * W := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (le_max_left _ _))
      (abs_nonneg _)
  have hh := mul_le_mul_of_nonneg_left (le_max_right ‖z‖ Z)
    (show 0 ≤ 1-|a| by linarith)
  change _ ≤ (1-ρ/2)*W
  change _ ≤ (1-|a|)*W at hh
  linarith only [he,hh,mul_le_mul_of_nonneg_right ha hw]

theorem Charge.table (hZ : Charge m n s t Q L Z) (hc : Cut s t L)
    (hq : SupportRow m k n s Q) (hs : Roster m k s) (h : Grid n T J) (hL : L ∣ J)
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hv : TableBound T J v (1-ρ)) :
    value t Q T J v + slack T J v * Z / 2 ≤ (1-ρ/2) * n + (m:ℝ)^290*J := by
  have he := grid_le (fun i hi j hj => point_charge (gridSignal t Q T i j) hρ
    (hv i hi j hj) hZ.nonneg)
  simp only [div_eq_mul_inv,grid_add,grid_mul,mul_grid] at he
  have hg := mul_le_mul_of_nonneg_left (hZ.grid hc hq hs h hL)
    (show 0 ≤ 1-ρ/2 by linarith)
  have hb := mul_nonneg hρ (mul_nonneg (pow_nonneg (Nat.cast_nonneg (α := ℝ) m) 290)
    (Nat.cast_nonneg (α := ℝ) J))
  unfold value slack
  linarith only [he,hg,hb]

theorem Cut.restore (hc : Cut s t L) (hs : Roster m k s)
    (hn : InBlock m n) (hn' : m^100 ≤ n) (h : Grid n T J) (hL : L ∣ J)
    (ha : Admissible n r (orderPoly m k) (listPoly t) G)
    (hu : Realizes n (orderPoly m k) (listPoly t) G u) (hub : ∀ j < n, |u j| ≤ 1)
    (he : Affordable k n s t E) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hδ : δ ≤ 1)
    (hv : TableBound T J v (1-ρ)) (hcost : Preserves m k T J s t (table J u) v B)
    (hslack : 2*(m:ℝ)^25*E ≤ slack T J v)
    (hbudget : δ*n + B + 2*(m:ℝ)^290*J ≤ ρ*n/2) :
    ∃ H, Feasible n r (orderPoly m k) (listPoly s) H (1-δ) := by
  by_contra hf
  obtain ⟨Q,Z,hq,hZ,hh⟩ := hc.obstruction hs hn hn' he (sub_nonneg.mpr hδ) ha hu hf
  have h1 := hq.toScaled.value hs hc h hL hub
  have h2 := hcost Q hq.toScaled
  have h3 := hZ.table hc hq hs h hL hρ hρ' hv
  have h4 := mul_le_mul_of_nonneg_right hslack hZ.nonneg
  linarith only [hh,h1,h2,h3,h4,hbudget]

theorem Grid.bound (h : Grid n T J) (hu : ∀ j < n, |u j| ≤ a) : TableBound T J (table J u) a :=
  fun _ hi j _ => h.table_bound hu hi j

theorem TableBound.slack (hv : TableBound T J v (1-ρ)) :
    (T:ℝ)*J*ρ ≤ Arithmetic.slack T J v := by
  rw [← grid_const,Arithmetic.slack]
  exact grid_le (fun i hi j hj => by linarith [hv i hi j hj])

theorem Preserves.refl (m k T J : ℕ) (s t : Finset ℕ) (v : Table) :
    Preserves m k T J s t v v 0 := fun _ _ => le_add_of_nonneg_right le_rfl

end
end Arithmetic
