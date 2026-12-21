import Arithmetic.ContinuousCriterion
import Arithmetic.ShortClosure

/-! Initial product with exactly the manuscript lcm. Only the length
spacing and the numerical cost estimates use the larger stride. -/
namespace Arithmetic.ContinuousTime
open Finset Polynomial
noncomputable section

def shortModulus (m k : ℕ) (a : ℝ) := (short m k a).lcm id

variable {m n J L k : ℕ} {a d ρ δ : ℝ} {G : ℤ[X]} {r : Bool}

theorem short_modulus_pos (m k : ℕ) (a : ℝ) : 0 < shortModulus m k a :=
  lcm_pos fun _ hd => powers_primePow (short_sub _ _ _ hd)

theorem shorter_cut (hm : Broad m) (hk : k ≤ cap m) (a : ℝ) :
    Cut (full m k) (short m k a) (shortModulus m k a) :=
  cut_lcm (fun _ hd => powers_primePow hd) (short_sub _ _ _)
    (fun _ hd hn => hm.lone hk (Subset.refl _) hd (short_omits hd hn).1)

theorem short_modulus_le (hs : Roster m k (short m k a)) :
    shortModulus m k a ≤ stride m k a := Nat.le_of_dvd (stride_pos _ _ _) hs.lcm_period

theorem smaller_grid (h : L ≤ J) (m n : ℕ) : gridCost m L n ≤ gridCost m J n := by
  unfold gridCost
  gcongr

theorem headroom.smaller (h : headroom m n J δ ρ d) (hle : L ≤ J) :
    headroom m n L δ ρ d := by
  apply le_trans _ h
  have hh := smaller_grid hle m n
  gcongr

theorem short_instance (hm : Broad m) (hr : Regular m) (hm' : 32768 ≤ m)
    (hk0 : 0 < k) (hk : k ≤ cap m) (ha : eps m ≤ a) (ha' : a ≤ 1)
    (hn : InBlock m n) (hn' : m^36 ≤ n) (hj : stride m k a ≤ n)
    (hf : Feasible n r (orderPoly m k) (listPoly (short m k a)) G (1-ρ))
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hcost : headroom m n (stride m k a) δ ρ d) :
    ∃ F, Instance m n k (shortModulus m k a) (full m k) (short m k a) r G F ρ δ d := by
  have ht := short_roster hm.room hk0 hk ha ha'
  have hl := short_modulus_le ht
  exact make_instance hr hm' hn hn' (full_roster hm.room hk0 hk) ht (shorter_cut hm hk a)
    (short_modulus_pos _ _ _) (hl.trans hj) hρ hρ' hf (hcost.smaller hl)

end
end Arithmetic.ContinuousTime
