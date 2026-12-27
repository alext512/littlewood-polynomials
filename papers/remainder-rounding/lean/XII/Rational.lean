import XII.Enumerate

/-! Exact rational margin and a decidable guard, without floating-point comparisons. -/
namespace XII
open Finset Filter Polynomial Arithmetic
open scoped Topology
section
namespace Compute

def exponent (a s t : ℕ) :=
  (a * min s.totient t.totient + s.totient - 1) / s.totient

def entry (m : ℕ → ℕ) (s t : ℕ) :=
  F167.primeRatio s t ^ exponent (m t) s t

def price (m : ℕ → ℕ) (n D s : ℕ) : ℚ :=
  (s:ℚ)^(m s+1) * (6 * max (1:ℚ) (m s) / n)^(m s) *
    ∏ t ∈ Icc 1 D, (entry m s t:ℚ)

def peak (m : ℕ → ℕ) (n D : ℕ) : ℚ :=
  (insert 1 ((Icc 1 D).image (price m n D))).max' (insert_nonempty _ _)

def half (n k : ℕ) : ℚ :=
  let D := chooseD n k
  let r := degreeB n k
  let E := 100 * r * F167.bits r n
  2^32 * (D:ℚ)^13 * peak (profile n k) n D ^ 2 * (E:ℚ)^3 / n

def delta (n k : ℕ) : ℚ := 2 * half n k

def gainNat (n k : ℕ) : ℕ :=
  ∏ d ∈ others k, if IsPrimePow d then d.minFac^count n k d else 1

def spanNat (n k : ℕ) : ℕ :=
  ∑ d ∈ others k, count n k d * (d-1)

def check (n k : ℕ) : Bool :=
  decide (0 < k ∧ (2*k)^4 ≤ n ∧ n % 2 = 0 ∧ 18*chooseD n k^7 ≤ n ∧
    delta n k ≤ 1 ∧ 4*spanNat n k ≤ n ∧
    4*(gainNat n k:ℚ)*2^k/(window n*(jump n k:ℚ)^k) ≤ half n k)

variable {n k s t D : ℕ}

theorem ceil_ratio (x y : ℕ) (hy : 0 < y) : (x+y-1)/y = ⌈(x:ℝ)/y⌉₊ := by
  have he (z : ℕ) : (x+y-1)/y ≤ z ↔ ⌈(x:ℝ)/y⌉₊ ≤ z := by
    rw [Nat.div_le_iff_le_mul hy,Nat.ceil_le,div_le_iff₀ (by positivity)]
    norm_cast
    omega
  exact le_antisymm ((he _).mpr le_rfl) ((he _).mp le_rfl)

theorem exponent_eq (a : ℕ) (hs : 0 < s) (t : ℕ) :
    exponent a s t = ⌈(a:ℝ)*min 1 ((t.totient:ℝ)/s.totient)⌉₊ := by
  have ht := Nat.totient_pos.mpr hs
  rw [exponent,ceil_ratio _ _ ht,Nat.cast_mul,Nat.cast_min,mul_div_assoc]
  have hv : (0:ℝ) < s.totient := by exact_mod_cast ht
  rcases le_total (s.totient:ℝ) t.totient with h|h
  · rw [min_eq_left h,min_eq_left ((one_le_div hv).mpr h),div_self hv.ne']
  rw [min_eq_right h,min_eq_right ((div_le_one hv).mpr h)]

theorem entry_eq (hs : 0 < s) (m : ℕ → ℕ) (t : ℕ) :
    entry m s t = F167.factor m s t := by
  rw [entry,exponent_eq _ hs,F167.factor]

theorem price_eq (m : ℕ → ℕ) (n D : ℕ) (hs : 0 < s) :
    (price m n D s:ℝ) = F167.priceAt m n D s := by
  rw [price,F167.priceAt]
  simp only [Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast,Rat.cast_div,Rat.cast_ofNat,
    Rat.cast_max,Rat.cast_one,Rat.cast_prod,entry_eq hs]

theorem peak_eq (m : ℕ → ℕ) (n D : ℕ) :
    (peak m n D:ℝ) = F167.amplitude m n D := by
  let S := insert (1:ℚ) ((Icc 1 D).image (price m n D))
  have hs : S.Nonempty := insert_nonempty _ _
  apply le_antisymm
  · have hm : peak m n D ∈ S := max'_mem S hs
    rcases mem_insert.mp hm with he|hu
    · rw [he,Rat.cast_one]
      exact F167.one_amp _ _ _
    obtain ⟨s,h,e⟩ := mem_image.mp hu
    rw [← e,price_eq m n D (mem_Icc.mp h).1]
    exact F167.le_amp h m n
  rw [F167.amplitude_spec]
  constructor
  · exact_mod_cast (le_max' S 1 (mem_insert_self _ _))
  intro s h
  rw [← price_eq m n D (mem_Icc.mp h).1,Rat.cast_le]
  exact le_max' S _ (mem_insert_of_mem (mem_image_of_mem _ h))

theorem half_eq (h : Range n k) : (half n k:ℝ) = halfSlack n k := by
  simp only [half,choose_eq h,degree_eq h,profile_eq h,Rat.cast_div,Rat.cast_mul,
    Rat.cast_pow,Rat.cast_ofNat,Rat.cast_natCast,peak_eq,Nat.cast_mul,Nat.cast_ofNat,
    halfSlack,F167.delta,F167.energy]

theorem delta_eq (h : Range n k) : (delta n k:ℝ) = slack n k := by
  rw [delta,Rat.cast_mul,Rat.cast_ofNat,half_eq h,slack]

theorem gain_eq (h : Range n k) : gainNat n k = gain n k := by
  simp only [gainNat,gain,count_eq h.pos h.order]

theorem span_eq (h : Range n k) : spanNat n k = spanCost n k := by
  simp only [spanNat,spanCost,count_eq h.pos h.order]

theorem check_iff (n k : ℕ) : check n k = true ↔ Guards n k := by
  rw [check,decide_eq_true_eq]
  by_cases h : Range n k
  · rw [choose_eq h,span_eq h,gain_eq h,← Nat.even_iff,← Rat.cast_le (K:=ℝ),
      delta_eq h,Rat.cast_one,← Rat.cast_le (K:=ℝ),half_eq h]
    push_cast
    exact ⟨fun ⟨_,_,a,b,c,d,e⟩ => ⟨h,a,b,c,d,e⟩,fun hg =>
      ⟨hg.pos,hg.long,hg.even,hg.many,hg.margin,hg.span,hg.step⟩⟩
  exact ⟨fun hh => False.elim (h ⟨hh.1,hh.2.1⟩),fun hg => False.elim (h hg.toRange)⟩

end Compute

end
end XII
