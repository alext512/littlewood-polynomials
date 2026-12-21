import Arithmetic.AddedFrequencies
import Arithmetic.LemmaOne
import Arithmetic.Rigidity

/-! Lemma 2 in the manuscript basis. The quantifiers range over the full
grid, all integral offsets and all real linear combinations of §5. -/
namespace Arithmetic.Grid
open Finset Filter Polynomial
open scoped Classical
noncomputable section

def modeCost (m k : ℕ) (s : Finset ℕ) :=
  LocalFourier.size (rowCount m k s) (LocalFourier.modulus m k)

def BaseSpan (m n k : ℕ) (s : Finset ℕ) (B : ℕ → ℝ) :=
  InSpan n (fun t : Wave m k (k+1) s => waves t) (fun j => (B j:ℂ))

def EnlargedSpan (m n k : ℕ) (s : Finset ℕ) (u : ℕ → ℝ) :=
  InSpan n (fun t : Enlarged m k s => enlarged t) (fun j => (u j:ℂ))

variable {m n k : ℕ} {a : ℝ} {s : Finset ℕ}

theorem modeCost_pos (m k : ℕ) (s : Finset ℕ) : 0 < modeCost m k s :=
  zero_lt_one.trans_le (LocalFourier.size_one _ (LocalFourier.modulus_pos _ _))

theorem modeCost_bound (hm : Regular m) (hs : Roster m k s) :
    16 * modeCost m k s ≤ energyBound m := by
  have hm' : (64:ℝ) ≤ m := by exact_mod_cast hm.room.1
  have hm1 : (1:ℝ) ≤ m := by linarith
  have h1 : (rowCount m k s:ℝ) ≤ (m:ℝ)^6 := by
    refine (rows_fifth hm hs.bound hs.sub).trans ?_
    rw [show (m:ℝ)^6 = (m:ℝ) * (m:ℝ)^5 by ring]
    have := scale_pos (show 0 < m by have := hm.ge; omega)
    exact mul_le_mul (by linarith) (pow_le_pow_left₀ this.le (scale_le m) _) (by positivity)
      (by positivity)
  have h2 : (k:ℝ)+3 ≤ (m:ℝ)^4 := by
    have hc : (k:ℝ) ≤ (m:ℝ)^3 := by exact_mod_cast hs.bound.trans (cap_size hm.ge)
    rw [show (m:ℝ)^4 = (m:ℝ)*(m:ℝ)^3 by ring]
    nlinarith [one_le_pow₀ (n := 3) hm1]
  have h3 : (m:ℝ)+2 ≤ (m:ℝ)^2 := by nlinarith
  rw [modeCost,LocalFourier.size_eq,energyBound]
  calc
    _ ≤ 16 * (1 + (m:ℝ)^6 * (m:ℝ)^4 * (m:ℝ)^2) := by gcongr
    _ ≤ (m:ℝ)^13 := by
      rw [← pow_add,← pow_add,show 6+4+2 = (12:ℕ) by decide,pow_succ (m:ℝ) 12]
      have he := one_le_pow₀ (n := 12) hm1
      linarith [mul_le_mul_of_nonneg_left hm' (zero_le_one.trans he)]
    _ ≤ _ := pow_le_pow_right₀ hm1 (by decide)

theorem base_span_iff (hs : Roster m k s) (B : ℕ → ℝ) :
    BaseSpan m n k s B ↔ Recurs n ((tablePoly (orderPoly m k) (listPoly s)).map toReal) B := by
  rw [← product_top hs,real_waves hs]
  rfl

theorem enlarged_span_iff (hs : Roster m k s) (u : ℕ → ℝ) :
    EnlargedSpan m n k s u ↔ Recurs n ((strongPoly m k).map toReal) u :=
  (enlarged_recurs hs u).symm

def CloseGrid (m n k : ℕ) (a : ℝ) : Prop :=
  let s := retained m k a
  let A := modeCost m k s
  let δ := delta m a / 16
  ∀ (u B : ℕ → ℝ) (g : ℕ → ℤ), BaseSpan m n k s B →
    (∀ i < n, u i = B i + (g i:ℝ)) → (∀ i < n, |u i| ≤ 1/2) →
    ∑ i ∈ range n, (u i)^2 ≤ 4 * A / δ →
    (∀ i < n, |u i| ≤ 1/(64*A)) ∧ EnlargedSpan m n k s u

theorem close_grid (hm : Regular m) (hc : CloseAt m) (hn : InBlock m n)
    (hk0 : 0 < k) (hk : k ≤ cap m) (ha : Allowed m a) : CloseGrid m n k a := by
  let s := retained m k a
  let A := modeCost m k s
  have hs : Roster m k s := ordinary_roster hm.room hk0 hk ha.1 (ha.2.trans (by norm_num))
  have hA : 16*A ≤ energyBound m := modeCost_bound hm hs
  have h0 : 0 < A := modeCost_pos _ _ _
  have hd := delta_pos m a
  intro u B g hB hu hu' he
  have hh : Recurs n ((basePoly m k a).map toReal) (u - Symmetry.liftZ g) := by
    refine ((base_span_iff hs B).mp hB).congr ?_
    intro i hi
    change B i = u i - (g i:ℝ)
    rw [hu i hi,add_sub_cancel_right]
  have hb : ∑ i ∈ range n, (u i)^2 ≤ 2 * (energyBound m / (delta m a / 2)) := by
    apply he.trans
    change 4*A / (delta m a / 16) ≤ _
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hA hd.le]
  obtain ⟨hl,hr⟩ := hc n k hn hk0 hk a ha u g hh hu' hb
  refine ⟨fun i hi => (hl i hi).trans ?_,(enlarged_span_iff hs u).mpr hr⟩
  apply one_div_le_one_div_of_le (by exact mul_pos (by norm_num) h0)
  change 64 * A ≤ _
  linarith

theorem lemma_two :
    ∀ᶠ m : ℕ in atTop, ∀ n k, InBlock m n → 0 < k → k ≤ cap m →
      ∀ a, Allowed m a → CloseGrid m n k a := by
  filter_upwards [regular_eventually,close_eventually] with m hm hc
  exact fun _ _ hn hk0 hk _ ha => close_grid hm hc hn hk0 hk ha

end
end Arithmetic.Grid
