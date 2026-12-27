import XII.Layout

/-! Width of actual short-table sums and both streams in every register join, including arbitrary partial sums. -/
namespace XII.Binary
open Finset Filter Polynomial Arithmetic
open scoped Topology
section

variable {n k i j m : ℕ}

theorem degree_lower (h : Range n k) : k ≤ (modulus n k).natDegree := by
  have ht := natDegree_le_of_dvd h.at_one h.monic.ne_zero
  rwa [natDegree_pow,← C_1,natDegree_X_sub_C,mul_one] at ht

theorem scalar_fits (h : Range n k) {x : ℤ} (hx : |x| ≤ 2*(digitBound n k:ℤ)^5) :
    fits n k x := h.fits_width (hx.trans (by gcongr; norm_num))

theorem input_fits (h : Range n k) {x : ℤ} (hx : |x| ≤ 2*(digitBound n k:ℤ)) :
    fits n k x := by
  have hb : 1 ≤ (digitBound n k:ℤ) := by exact_mod_cast h.digit_pos
  exact scalar_fits h (hx.trans (by
    gcongr
    simpa only [pow_one] using pow_le_pow_right₀ hb (by decide : 1 ≤ 5)))

theorem linear_fits (h : Range n k) {x : ℤ} (hx : |x| ≤ ((2 * digitBound n k ^ 3:ℕ):ℤ)) :
    fits n k x := by
  have hb : 1 ≤ (digitBound n k:ℤ) := by exact_mod_cast h.digit_pos
  rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] at hx
  exact scalar_fits h (hx.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hb (by decide : 3 ≤ 5)) (by norm_num)))

theorem short_fits (h : Guards n k) (i : ℕ) (hm : m ≤ (modulus n k).natDegree)
    (S : Finset ℕ) (hs : S ⊆ range (modulus n k).natDegree) :
    let F := modulus n k
    let x := ∑ a ∈ S, F.coeff a * extend F.natDegree F.coeff m (m+a) i
    fits n k x ∧ fits n k (-x) := by
  have he : m + (modulus n k).natDegree ≤ n := by have := h.mod_room; omega
  have hu := h.coord_step_width i m he S hs
  have hh : ∑ a ∈ S, (modulus n k).coeff a *
      extend (modulus n k).natDegree (modulus n k).coeff m (m+a) i =
      ∑ a ∈ S, (modulus n k).coeff a * coord (modulus n k) (m+a) i :=
    sum_congr rfl fun a ha => by
      rw [extend_spec h.monic m (Nat.add_lt_add_left (mem_range.mp (hs ha)) m)]
  dsimp only
  rw [hh]
  have hw := linear_fits h.toRange (hu.trans (by
    exact_mod_cast Nat.le_mul_of_pos_left (digitBound n k ^ 3) (by decide : 0 < 2)))
  exact ⟨hw,by simpa only [fits,abs_neg] using hw⟩

def subtotal (C : ℕ → Vec) (A B : Vec) (i : ℕ) (S : Finset (ℕ × ℕ)) :=
  ∑ ab ∈ S, A ab.1 * B ab.2 * C (ab.1+ab.2) i

theorem join_fits (h : Guards n k) (hj : j ≤ n) (hm : m ≤ n) (i : ℕ)
    (S : Finset (ℕ × ℕ)) (hs : S ⊆ range (modulus n k).natDegree ×ˢ range (modulus n k).natDegree) :
    let F := modulus n k
    let u := table F.natDegree F.coeff j
    let v := table F.natDegree F.coeff m
    let z := subtotal (blocks F.natDegree F.coeff) u.1 v.1 i S
    let y := subtotal (blocks F.natDegree F.coeff) u.1 v.2 i S
    fits n k z ∧ fits n k y ∧ fits n k (u.2 i + y) := by
  let F := modulus n k
  let a := registers F j
  let b := registers F m
  have ha := h.register_size hj
  have hb := h.register_size hm
  have prod (V : ℤ[X]) (hv : Size (digitBound n k) V) :
      |subtotal (blocks F.natDegree F.coeff) a.1.coeff V.coeff i S| ≤
        (digitBound n k:ℤ)^5 := by
    have hh := h.product_width i ha.1 hv S hs
    rw [Nat.cast_pow] at hh
    refine le_trans (le_of_eq (congrArg abs ?_)) hh
    refine sum_congr rfl fun ab hab => ?_
    obtain ⟨hu,hv⟩ := mem_product.mp (hs hab)
    rw [mem_range] at hu hv
    have he : ab.1+ab.2 ≤ 2*F.natDegree := by unfold F; omega
    rw [blocks_spec h.monic he]
  simp only [table_spec h.toRange,encode]
  have hu : 1 ≤ (digitBound n k:ℤ) := by exact_mod_cast h.digit_pos
  have ht := pow_le_pow_right₀ hu (by decide : 1 ≤ 5)
  rw [pow_one] at ht
  have hx := prod b.1 hb.1
  have hy := prod b.2 hb.2
  exact ⟨scalar_fits h.toRange (hx.trans (by omega)),scalar_fits h.toRange (hy.trans (by omega)),
    scalar_fits h.toRange ((abs_add_le _ _).trans ((add_le_add (ha.2 i) hy).trans (by omega)))⟩

end
end XII.Binary
