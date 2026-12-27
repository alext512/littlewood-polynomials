import Arithmetic.Scale
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Simultaneous union over orders and flags, followed by summation through
an arbitrary cutoff. Both losses can be paid out of an arbitrary positive
exponent. No onset of the per-request bound may depend on the request. -/

namespace Arithmetic
open Finset Filter
open scoped Classical
noncomputable section

variable {m n N : ℕ} {a b : ℝ}

theorem block_mono : Monotone block := fun _ _ h => Nat.pow_le_pow_right (by decide) h

theorem block_log (hn : 0 < n) : InBlock (ell n) n := by
  refine ⟨Nat.pow_log_le_self 2 hn.ne', ?_⟩
  rw [← block_succ]
  exact Nat.lt_pow_succ_log_self (by decide) n

theorem InBlock.log_eq (hn : InBlock m n) : ell n = m := by
  apply Nat.log_eq_of_pow_le_of_lt_pow hn.1
  change n < block (m+1)
  rw [block_succ]
  exact hn.2

theorem ell_atTop : Tendsto ell atTop atTop := by
  apply tendsto_atTop.2
  exact fun n => (eventually_ge_atTop (block n)).mono fun _ h =>
    Nat.le_log_of_pow_le (by decide) h

theorem block_pow (m : ℕ) (b : ℝ) :
    (block m : ℝ) ^ b = ((2:ℝ) ^ b) ^ m := by
  unfold block
  push_cast
  rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),mul_comm,
    Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]

theorem poly_le_block_pow (d : ℕ) (hb : 0 < b) :
    ∀ᶠ m : ℕ in atTop, (m:ℝ)^d ≤ (block m : ℝ) ^ b := by
  have h := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) d
    (Real.one_lt_rpow (by norm_num : (1:ℝ) < 2) hb)).def (by norm_num : (0:ℝ) < 1)
  filter_upwards [h] with m hm
  rw [block_pow]
  simpa only [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (m : ℝ) ^ d),
    abs_of_nonneg (by positivity : 0 ≤ ((2:ℝ)^b)^m),one_mul] using hm

theorem biUnion_real_le {ι : Type*} (s : Finset ι) (D : ι → Finset ℕ)
    (h : ∀ i ∈ s, ((D i).card : ℝ) ≤ a) :
    ((s.biUnion D).card : ℝ) ≤ (s.card : ℝ) * a := by
  calc _
      ≤ (↑(∑ i ∈ s, (D i).card) : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ _ := by
      rw [Nat.cast_sum, ← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum h

def gaps (m k : ℕ) (r : Bool) : Finset ℕ :=
  (Ico (block m) (2 * block m)).filter fun n => Outer m n k r ∧ ¬ Inner m n k r

theorem mem_exceptions : n ∈ exceptions m ↔ InBlock m n ∧ Disagrees m n := by
  simp only [exceptions,mem_filter,mem_Ico,InBlock]

theorem mem_gaps {k : ℕ} {r : Bool} :
    n ∈ gaps m k r ↔ InBlock m n ∧ Outer m n k r ∧ ¬ Inner m n k r := by
  simp only [gaps,mem_filter,mem_Ico,InBlock]

theorem exceptions_eq_union (m : ℕ) :
    exceptions m = ((Icc 1 (cap m)) ×ˢ (univ : Finset Bool)).biUnion
      fun t => gaps m t.1 t.2 := by
  ext n
  rw [mem_exceptions,mem_biUnion]
  constructor
  · rintro ⟨hn,k,hk,r,ho,hi⟩
    exact ⟨(k,r), mem_product.mpr ⟨mem_Icc.mpr ⟨hk, ho.choose_spec.2.1⟩,mem_univ _⟩,
      mem_gaps.mpr ⟨hn,ho,hi⟩⟩
  · rintro ⟨⟨k,r⟩,hk,hn⟩
    obtain ⟨hn,ho,hi⟩ := mem_gaps.mp hn
    exact ⟨hn,k,(mem_Icc.mp (mem_product.mp hk).1).1,r,ho,hi⟩

theorem simultaneous_le (h : ∀ k : ℕ, 0 < k → k ≤ cap m →
    ∀ r : Bool, ((gaps m k r).card : ℝ) ≤ a) :
    ((exceptions m).card : ℝ) ≤ (2 * (cap m : ℝ)) * a := by
  rw [exceptions_eq_union]
  have hs : ((Icc 1 (cap m)) ×ˢ (univ : Finset Bool)).card = 2 * cap m := by
    simp [Nat.card_Icc,mul_comm]
  rw [← Nat.cast_ofNat (R := ℝ) (n := 2),← Nat.cast_mul,← hs]
  apply biUnion_real_le
  rintro ⟨k,r⟩ hk
  obtain ⟨hl,hu⟩ := mem_Icc.mp (mem_product.mp hk).1
  exact h k hl hu r

/-- Uniform per-request estimate at exponent a+o(1). -/
def PerRequest (a : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ m : ℕ in atTop, ∀ k : ℕ, 0 < k → k ≤ cap m →
    ∀ r : Bool, ((gaps m k r).card : ℝ) ≤ (block m : ℝ) ^ (a+η)

def ByBlock (D : ℕ → Finset ℕ) (a : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ m : ℕ in atTop,
    ((D m).card : ℝ) ≤ (block m : ℝ) ^ (a+η)

theorem PerRequest.simultaneous (h : PerRequest a) : ByBlock exceptions a := by
  intro η hη
  filter_upwards [h (η/2) (by linarith),poly_le_block_pow 3 (show 0 < η/2 by linarith),
    eventually_ge_atTop 4] with m h1 h2 hm
  have hc : 2 * cap m ≤ m^3 := by
    calc _
        ≤ 4 * m^2 := by have := cap_upper (show 2 ≤ m by omega); omega
      _ ≤ m * m^2 := Nat.mul_le_mul_right _ hm
      _ = _ := by ring
  have h3 : 2 * (cap m : ℝ) ≤ (block m : ℝ) ^ (η/2) :=
    le_trans (by exact_mod_cast hc : 2 * (cap m:ℝ) ≤ (m:ℝ)^3) h2
  refine (simultaneous_le h1).trans ((mul_le_mul_of_nonneg_right h3 (by positivity)).trans ?_)
  rw [← Real.rpow_add (by exact_mod_cast block_pos m : (0:ℝ) < block m),
    show η/2 + (a+η/2) = a+η by ring]

end
end Arithmetic
