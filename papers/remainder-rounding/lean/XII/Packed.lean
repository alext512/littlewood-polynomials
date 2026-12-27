import XII.Memory

/-! The executable decision factors through d bounded digits for each of the monic modulus and the candidate. -/
namespace XII.Binary
open Finset Filter Polynomial Arithmetic
open scoped Topology
section

variable {d n k B i j : ℕ} {a : Bool} {R : ℤ[X]} {c : ℝ} {f g : Vec}

/-- Exactly d base-(2B+1) digits. -/
abbrev Digits (d B : ℕ) := Fin d → Fin (2*B+1)

def unpack (u : Digits d B) : Vec := fun j =>
  if h : j < d then ((u ⟨j,h⟩).val:ℤ) - B else 0

def pack (d B : ℕ) (f : Vec) (hf : ∀ i, |f i| ≤ (B:ℤ)) : Digits d B :=
  fun i => ⟨(f i + B).toNat,by have := abs_le.mp (hf i); omega⟩

theorem unpack_low (hf : ∀ i, |f i| ≤ (B:ℤ)) (hi : i < d) :
    unpack (pack d B f hf) i = f i := by
  rw [unpack,dif_pos hi,pack]
  dsimp only
  have := abs_le.mp (hf i)
  omega

theorem unpack_size (u : Digits d B) (i : ℕ) : |unpack u i| ≤ (B:ℤ) := by
  rw [abs_le,unpack]
  split_ifs with h
  · have := (u ⟨i,h⟩).isLt
    omega
  omega

noncomputable def asPoly (u : Digits d B) := wordPoly ℤ d (unpack u)

theorem asPoly_short (hd : 0 < d) (u : Digits d B) : (asPoly u).natDegree < d :=
  (word_degree _ _).trans_lt (by omega)

theorem asPoly_coeff (hd : 0 < d) (u : Digits d B) :
    (asPoly u).coeff = unpack u := by
  funext i
  by_cases h : i < d
  · exact word_coeff _ h
  rw [coeff_eq_zero_of_natDegree_lt ((asPoly_short hd u).trans_le (le_of_not_gt h)),
    unpack,dif_neg h]

theorem asPoly_pack (hr : R.natDegree < d) (hb : Size B R) :
    asPoly (pack d B R.coeff hb) = R := by
  ext i
  rw [asPoly_coeff ((Nat.zero_le _).trans_lt hr)]
  by_cases hi : i < d
  · exact unpack_low hb hi
  rw [unpack,dif_neg hi,coeff_eq_zero_of_natDegree_lt (hr.trans_le (le_of_not_gt hi))]

theorem blocks_congr (hf : ∀ i < d, f i = g i) : blocks d f = blocks d g := by
  have he (m : ℕ) : extend d f m = extend d g m := by
    induction m with
    | zero => rfl
    | succ m ih =>
      funext j i
      rw [extend,extend,ih]
      dsimp only
      split
      · congr 1
        exact sum_congr rfl fun a ha => by rw [hf a (mem_range.mp ha)]
      rfl
  exact he _

theorem verify_congr (hf : ∀ i < d, f i = g i) (R : Vec) :
    verify n k d a f R = verify n k d a g R := by
  simp only [verify,origin,table,blocks_congr hf]

def verifyDigits (n k : ℕ) (a : Bool) (f u : Digits d B) : Bool :=
  verify n k d a (unpack f) (unpack u)

theorem digits_spec (h : Guards n k)
    (u : Digits (modulus n k).natDegree (digitBound n k)) :
    verifyDigits n k a (pack (modulus n k).natDegree (digitBound n k)
      (modulus n k).coeff h.size_F_digit) u =
      verify n k (modulus n k).natDegree a (modulus n k).coeff (asPoly u).coeff := by
  have hd := (Nat.zero_le _).trans_lt (h.reduced 0)
  rw [verifyDigits,asPoly_coeff hd]
  exact verify_congr (fun _ hi => unpack_low h.size_F_digit hi) _

/-- Exact finite data at the arithmetic side of the real-image test. -/
theorem digits_iff (h : Guards n k) (hc : c ≤ 1) :
    Test n k a c ↔ ∃ u : Digits (modulus n k).natDegree (digitBound n k),
      verifyDigits n k a (pack (modulus n k).natDegree (digitBound n k)
        (modulus n k).coeff h.size_F_digit) u = true ∧ RealImage n k c (asPoly u) := by
  have hd := (Nat.zero_le _).trans_lt (h.reduced 0)
  rw [verify_iff h hc]
  simp only [digits_spec h]
  constructor
  · rintro ⟨R,hr,hb,ht,hi⟩
    refine ⟨pack _ _ R.coeff hb,?_⟩
    rw [asPoly_pack hr hb]
    exact ⟨ht,hi⟩
  rintro ⟨u,ht,hi⟩
  exact ⟨_,asPoly_short hd u,by rw [Size,asPoly_coeff hd]; exact unpack_size u,ht,hi⟩

end
end XII.Binary
