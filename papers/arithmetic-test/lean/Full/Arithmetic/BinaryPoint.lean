import Arithmetic.BinaryRoots

/-! Pointwise nonvanishing at every missing odd prime root.
The field and the map out of the binary coefficients are arbitrary. -/
namespace Arithmetic
open Polynomial Finset
noncomputable section

variable {m n k p : ℕ} {s : Finset ℕ} {G : ℤ[X]} {K : Type} [Field K] {z : K}

theorem ones_at (φ : F₂ →+* K) (z : K) (n : ℕ) :
    eval₂ φ z (ones F₂ n) * (z-1) = z^n-1 := by
  have he : ones F₂ n * (X-1) = X^n-1 := geom_sum_mul _ _
  rw [← eval_map]
  simpa only [Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_pow,map_X,Polynomial.map_one,
    eval_mul,eval_sub,eval_X,eval_one,eval_pow] using congrArg (fun F => eval z (F.map φ)) he

theorem Lone.at_missing (hp : Lone p s) (hn : ¬p ∣ n)
    (ha : Parity n (orderPoly m k) (listPoly s) G) (φ : F₂ →+* K) (hz : IsPrimitiveRoot z p) :
    eval₂ φ z (ones F₂ n) ≠ 0 ∧ eval₂ φ z ((orderPoly m k).map modTwo) ≠ 0 ∧
      eval₂ φ z (G.map modTwo) ≠ 0 := by
  letI : Fact p.Prime := ⟨hp.prime⟩
  have hu : eval₂ φ z (ones F₂ n) ≠ 0 := by
    intro h
    have he := ones_at φ z n
    rw [h,zero_mul,eq_comm,sub_eq_zero] at he
    exact hn ((hz.pow_eq_one_iff_dvd n).mp he)
  have he : eval₂ φ z (cyclotomic p F₂) = 0 := by
    rw [cyclotomic_prime]
    change eval₂ φ z (ones F₂ p) = 0
    apply (mul_eq_zero.mp _).resolve_right (sub_ne_zero.mpr (hz.ne_one hp.prime.one_lt))
    rw [ones_at,hz.pow_eq_one,sub_self]
  obtain ⟨Q,hq,hV⟩ := ha
  have hv := Polynomial.map_dvd modTwo
    (show cyclotomic p ℤ ∣ listPoly s from dvd_prod_of_mem _ hp.mem)
  rw [map_cyclotomic] at hv
  obtain ⟨R,hR⟩ := hv.trans hV
  have ht := congrArg (eval₂ φ z) hR
  rw [eval₂_sub,eval₂_mul,he,zero_mul,sub_eq_zero] at ht
  refine ⟨hu,?_⟩
  rw [hq,eval₂_mul,← ht] at hu
  exact ⟨left_ne_zero_of_mul hu,right_ne_zero_of_mul hu⟩

def binaryPart (n : ℕ) := 2 ^ n.factorization 2

theorem Roster.binary_part (hs : Roster m k s) (hn : 0 < n)
    (hq : (orderPoly m k).map modTwo ∣ ones F₂ n) : k < binaryPart n := by
  have he := Nat.ordProj_mul_ordCompl_eq_self n 2
  rw [mul_comm] at he
  exact hs.binary_length (Nat.not_dvd_ordCompl Nat.prime_two hn.ne') he.symm hq

theorem binary_root_order [CharP K 2] (hn : 0 < n) (hp : 1 < p)
    (hd : p ∣ n) (hz : IsPrimitiveRoot z p) :
    rootMultiplicity z (ones K n) = binaryPart n := by
  have he := Nat.ordProj_mul_ordCompl_eq_self n 2
  rw [mul_comm] at he
  exact odd_primitive_multiplicity (Nat.not_dvd_ordCompl Nat.prime_two hn.ne') he.symm hp hd hz

theorem Lone.zero_component (hp : Lone p s) (hs : Roster m k s)
    (hn : 0 < n) (hd : p ∣ n) (hq : (orderPoly m k).map modTwo ∣ ones F₂ n)
    (r : Bool) :
    mult m k p ≤ k ∧ k < binaryPart n ∧
      Admissible n r (orderPoly m k) (listPoly {p}) 0 := by
  refine ⟨mult_le _ _ _,hs.binary_part hn hq,?_⟩
  obtain ⟨Q,hQ⟩ := hq
  refine ⟨⟨Q,hQ,?_⟩,fun _ => ?_⟩
  · simpa only [listPoly,prod_singleton,map_cyclotomic,Polynomial.map_zero,zero_sub,dvd_neg]
      using hp.binary_reset hs hn hd hQ
  · simp [ClassMirror]

theorem Roster.reset_all {t : Finset ℕ} {r : Bool} (hs : Roster m k s) (hn : InBlock m n)
    (ht : t ⊆ s) (hl : ∀ p ∈ s, p ∉ t → Lone p s)
    (ha : Admissible n r (orderPoly m k) (listPoly t) G) :
    ∃ B, Admissible n r (orderPoly m k) (listPoly s) B ∧ listPoly t ∣ G - B ∧
      ∀ p ∈ s, p ∉ t → Restored m k n p B ∧
        (p ∣ n → ∀ z : ℂ, IsPrimitiveRoot z p → ∀ j ≤ mult m k p,
          pair ((orderPoly m k * B).map toC) z j = 0) := by
  obtain ⟨B,hB,he,hr⟩ := hs.glue hn ht hl ha
  exact ⟨B,hB,he,fun p hp h => ⟨hr p hp h,fun hd _ hz =>
    (hr p hp h).vanish (hl p hp h) hs hd hz⟩⟩

end
end Arithmetic
