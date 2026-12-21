import Arithmetic.MissingFee
import Arithmetic.MomentKernel

/-! A real, periodic, mean-zero residue function with all the
prescribed normalized evaluations at one missing prime. -/
namespace Arithmetic
open Polynomial Finset Filter
open scoped ComplexConjugate Classical
noncomputable section

def residueMean (d : ℕ) (g : ℕ → ℝ) (z : ℂ) := (∑ j ∈ range d, (g j:ℂ)*z^j) / d

variable {m k n p d j : ℕ} {Y : ℂ → ℂ} {E : ℝ} {G : ℤ[X]} {s : Finset ℕ}

theorem inverseDFT_coeff (hd : 0 < d) (hj : j < d)
    (hy : ∀ z, IsPrimitiveRoot z d → ‖Y z‖ ≤ E) :
    (d:ℝ) * ‖(inverseDFT d Y).coeff j‖ ≤ d.totient * E := by
  rw [inverseDFT,finset_sum_coeff]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
  rw [mul_sum,← Complex.card_primitiveRoots,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro z hz
  have he := (mem_primitiveRoots hd).mp hz
  rw [coeff_C_mul,window,word_coeff _ hj,norm_mul,norm_div,norm_pow,norm_inv,
    primitive_norm hd he,inv_one,one_pow,Complex.norm_natCast]
  rw [mul_left_comm,mul_one_div,div_self (by positivity : (d:ℝ) ≠ 0),mul_one]
  exact hy z he

theorem residue_profile (hd : 1 < d)
    (hc : ∀ z, IsPrimitiveRoot z d → conj (Y z) = Y (conj z))
    (hy : ∀ z, IsPrimitiveRoot z d → ‖Y z‖ ≤ E) :
    ∃ g : ℕ → ℝ, Function.Periodic g d ∧ (∀ j, |g j| ≤ d.totient * E) ∧
      (∑ j ∈ range d, g j) = 0 ∧ ∀ z, IsPrimitiveRoot z d → residueMean d g z = Y z := by
  have hd0 : 0 < d := by omega
  obtain ⟨B,hB,hb⟩ := inverseDFT_spec hd0 hc
  let g (j : ℕ) := (d:ℝ) * B.coeff (j%d)
  have he (z : ℂ) : residueMean d g z = eval z (inverseDFT d Y) := by
    have hu : wordPoly ℂ d (B.map rC).coeff = inverseDFT d Y := by
      rw [word_of_coeff hd0 (natDegree_map_le.trans (by omega)),hb]
    rw [← hu,residueMean,wordPoly,eval_finset_sum,sum_div]
    refine sum_congr rfl fun j hj => ?_
    have hne : (d:ℂ) ≠ 0 := by exact_mod_cast hd0.ne'
    unfold g
    rw [Nat.mod_eq_of_lt (mem_range.mp hj),eval_mul,eval_C,eval_pow,eval_X,coeff_map,
      Complex.ofReal_mul,Complex.ofReal_natCast,mul_assoc,mul_div_cancel_left₀ _ hne]
    rfl
  refine ⟨g,fun j => by simp [g],?_,?_,?_⟩
  · intro j
    have ht := inverseDFT_coeff hd0 (Nat.mod_lt j hd0) hy
    rw [← hb,coeff_map] at ht
    simpa [g,abs_mul,rC] using ht
  · have hh := he 1
    have hn : (1:ℂ) ∉ primitiveRoots d ℂ := fun h =>
      (ne_of_gt hd) (((mem_primitiveRoots hd0).mp h).unique IsPrimitiveRoot.one)
    rw [inverseDFT_at hd0 (one_pow d) Y,if_neg hn,residueMean,_root_.div_eq_zero_iff] at hh
    have ht := hh.resolve_right (by exact_mod_cast hd0.ne' : (d:ℂ) ≠ 0)
    simpa only [one_pow,mul_one,← Complex.ofReal_sum,Complex.ofReal_eq_zero] using ht
  intro z hz
  rw [he,inverseDFT_at hd0 hz.pow_eq_one,if_pos ((mem_primitiveRoots hd0).mpr hz)]

theorem Lone.forty_nine (hp : Lone p s) (hs : Roster m k s) (hm : ¬p ∣ n)
    (ha : Parity n (orderPoly m k) (listPoly s) G) :
    ∃ z : ℂ, IsPrimitiveRoot z p ∧ sizeAt m (ratio m k p) ≤ ‖aeval z (orderPoly m k * G)‖ := by
  have := hs.room.1
  rw [cost_ratio (by omega)]
  exact hp.lower hs hm ha

theorem Lone.normalized_lower (hp : Lone p s) (hs : Roster m k s) (hn : InBlock m n)
    (hm : ¬p ∣ n) (ha : Parity n (orderPoly m k) (listPoly s) G) :
    ∃ z : ℂ, IsPrimitiveRoot z p ∧
      sizeAt m (ratio m k p - 1)/2 ≤ ‖Legendre.required m n k G z 0‖ := by
  obtain ⟨z,hz,h⟩ := hp.forty_nine hs hm ha
  have hh : (n:ℝ) ≤ 2*(block m:ℝ) := by exact_mod_cast hn.2.le
  have hn' := hn.pos
  refine ⟨z,hz,?_⟩
  rw [Legendre.required_zero,eval_toC,norm_div,Complex.norm_natCast,le_div_iff₀ (by positivity)]
  calc _
      ≤ sizeAt m (ratio m k p - 1)/2 * (2*(block m:ℝ)) :=
        mul_le_mul_of_nonneg_left hh (by have := sizeAt_pos m (ratio m k p - 1); positivity)
    _ = sizeAt m (ratio m k p) := by
      rw [← mul_assoc,div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),sizeAt_mul_block,sub_add_cancel]
    _ ≤ _ := h

theorem Restored.profile (hh : Restored m k n p G) (hp : Lone p s) (hs : Roster m k s)
    (hn : InBlock m n) (hm : ¬p ∣ n) :
    ∃ g : ℕ → ℝ, Function.Periodic g p ∧ (∀ j, |g j| ≤
      (m:ℝ)^16 * sizeAt m (ratio m k p - 1)) ∧ (∑ j ∈ range p, g j) = 0 ∧
      ∀ z, IsPrimitiveRoot z p → residueMean p g z = Legendre.required m n k G z 0 := by
  let Y (z : ℂ) := Legendre.required m n k G z 0
  have h0 := hs.room.1
  have h1 : 0 < m := by omega
  have hn' := hn.pos
  have hc (z : ℂ) (_ : IsPrimitiveRoot z p) : conj (Y z) = Y (conj z) :=
    (Legendre.required_conj _ _ _ _ _ _).symm
  have hy (z : ℂ) (hz : IsPrimitiveRoot z p) :
      ‖Y z‖ ≤ (m:ℝ)^11 * sizeAt m (ratio m k p - 1) := by
    have hu := hh.price hp hs hm hz
    rw [pair_zero,← cost_ratio h1] at hu
    unfold Y
    rw [Legendre.required_zero,norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity)]
    refine hu.trans ?_
    have hp' := sizeAt_pos m (ratio m k p - 1)
    have hB : (block m:ℝ) ≤ n := by exact_mod_cast hn.1
    have ht := sizeAt_mul_block m (ratio m k p - 1)
    rw [sub_add_cancel] at ht
    rw [← ht,← mul_assoc]
    exact mul_le_mul_of_nonneg_left hB (by positivity)
  obtain ⟨g,hg,hb,he,hr⟩ := residue_profile hp.prime.one_lt hc hy
  refine ⟨g,hg,fun j => (hb j).trans ?_,he,hr⟩
  have he' : (p.totient:ℝ) ≤ (m:ℝ)^5 := by
    exact_mod_cast (Nat.totient_le p).trans (extra_le h0 hs.room.2.1 hs.bound (hs.sub hp.mem))
  rw [← mul_assoc,show 16 = 5+11 by decide,pow_add]
  have := sizeAt_pos m (ratio m k p - 1)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he' (by positivity)) (by positivity)

theorem fifty (η : ℝ) (hη : 0 < η) :
    ∀ᶠ m : ℕ in atTop, ∀ k n p, 0 < k → k ≤ cap m → InBlock m n →
      p ∈ full m k → Large m p.minFac → ¬p ∣ n →
      (orderPoly m k).map modTwo ∣ ones F₂ n → ∀ r : Bool,
      ∃ G, Admissible n r (orderPoly m k) (listPoly (full m k)) G ∧
        (∀ z : ℂ, IsPrimitiveRoot z p →
          ‖aeval z (orderPoly m k * G)‖ ≤ sizeAt m (ratio m k p+η)) ∧
        ∃ g : ℕ → ℝ, Function.Periodic g p ∧ (∀ j, |g j| ≤ sizeAt m (ratio m k p-1+η)) ∧
          (∑ j ∈ range p, g j) = 0 ∧
          ∀ z, IsPrimitiveRoot z p → residueMean p g z = Legendre.required m n k G z 0 := by
  filter_upwards [broad_eventually,poly_le_block_pow 16 hη] with m hm he
  intro k n p hk0 hk hn hp hl hd hq r
  have hs := full_roster hm.room hk0 hk
  have h := hm.lone hk (Subset.refl _) hp hl
  obtain ⟨G,hG,hg⟩ := h.fifty (r := r) hs hn hd hq
  have hm' := hm.room.1
  have h0 : 0 < m := by omega
  have ht : (2:ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
  have h1 : (p:ℝ) ≤ (m:ℝ)^5 := by exact_mod_cast extra_le hm' hm.room.2.1 hk (hs.sub hp)
  have hh (z : ℂ) (hz : IsPrimitiveRoot z p) :
      ‖aeval z (orderPoly m k * G)‖ ≤ (m:ℝ)^16 * Real.exp (score k p) := by
    refine (hg z hz).trans ?_
    have hu := missingScalar_le h.prime k
    calc _
        ≤ (m:ℝ)*((m:ℝ)^5 * Real.exp (score k p))*(m:ℝ)^5 := by
          apply mul_le_mul _ h1 (by positivity) (by positivity)
          exact mul_le_mul ht (hu.trans (mul_le_mul_of_nonneg_right h1
            (Real.exp_pos _).le)) (by positivity) (by positivity)
      _ = (m:ℝ)^11 * Real.exp (score k p) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by decide)) (Real.exp_pos _).le
  rw [← sizeAt_eq] at he
  refine ⟨G,hG,fun z hz => (hh z hz).trans ?_,?_⟩
  · rw [sizeAt_add,cost_ratio h0,mul_comm]
    exact mul_le_mul_of_nonneg_left he (Real.exp_pos _).le
  have hr : Restored m k n p G :=
    ⟨fun h' => (hd h').elim,fun _ z hz => (hg z hz).trans (missing_fee h.prime k)⟩
  obtain ⟨g,hu,hb,hz,hg'⟩ := hr.profile h hs hn hd
  refine ⟨g,hu,fun j => (hb j).trans ?_,hz,hg'⟩
  rw [sizeAt_add,mul_comm]
  exact mul_le_mul_of_nonneg_left he (sizeAt_pos _ _).le

end
end Arithmetic
