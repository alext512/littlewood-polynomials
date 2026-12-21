import Symmetry.Orbit
import Biased.Criterion

/-! Counting distinct length-n sign words, encoded by functions Fin n → Bool.
The four profile classes have equal cardinality. A bound on each individual
probability converts the finite Fourier test to a lower bound in each class. -/

namespace Symmetry.Orbit
open Finset Obstruction Obstruction.Search Biased
noncomputable section

variable {n s k L : ℕ} {S T : Choice} {x : Sample n} {a : ℤ}

def decode (x : Sample n) (i : ℕ) : ℤ :=
  if hi : i < n then sign (x ⟨i,hi⟩) else 0

theorem signs_decode (x : Sample n) : Signs n (decode x) := by
  intro i hi
  simp only [decode, dif_pos hi, sign]
  split <;> simp

def perm (r : Bool) (a : ℤ) (x : Sample n) : Sample n :=
  fun i => if a = 1 then x ⟨flip r n i,flip_lt r i.isLt⟩ else
    !(x ⟨flip r n i,flip_lt r i.isLt⟩)

theorem perm_invol (r : Bool) (a : ℤ) (x : Sample n) : perm r a (perm r a x) = x := by
  funext i
  have e : (⟨flip r n (flip r n i),flip_lt r (flip_lt r i.isLt)⟩ : Fin n) = i :=
    Fin.ext (flip_twice r i.isLt)
  by_cases h : a = 1 <;> simp [perm,h,e]

theorem decode_perm (r : Bool) (ha : a ∈ ({1,-1} : Finset ℤ)) (x : Sample n)
    {i : ℕ} (hi : i < n) :
    decode (perm r a x) i = move r a n (decode x) i := by
  simp only [mem_insert, mem_singleton] at ha
  simp only [decode, dif_pos hi, move, dif_pos (flip_lt r hi), perm]
  rcases ha with rfl | rfl
  · simp
  · cases x ⟨flip r n i,flip_lt r hi⟩ <;> simp [sign]

def profileWords (n s : ℕ) (T : Choice) : Finset (Sample n) := by
  classical
  exact univ.filter (fun x => Order n (decode x) (28*s+4) ∧
    Reads 29 n s (decode x) (vector n T))

theorem mem_profileWords : x ∈ profileWords n s T ↔
    Order n (decode x) (28*s+4) ∧ Reads 29 n s (decode x) (vector n T) := by
  classical
  simp [profileWords]

theorem group_le (h : Layout n s) (hS : S ∈ candidates) (hT : T ∈ candidates) :
    (profileWords n s S).card ≤ (profileWords n s T).card := by
  obtain ⟨r,a,ha,e⟩ := transport h hS hT
  apply card_le_card_of_injOn (perm r a)
  · intro x hx
    obtain ⟨ho,hr⟩ := mem_profileWords.mp hx
    apply mem_profileWords.mpr
    constructor
    · intro t ht
      refine Eq.trans ?_ (move_order r a ho t ht)
      apply sum_congr rfl
      intro i hi
      rw [decode_perm r ha x (mem_range.mp hi)]
    · intro j hj
      refine Eq.trans ?_ (e _ (signs_decode x) ho hr j hj)
      exact sum_congr rfl fun _ hi => decode_perm r ha x (fiber_lt hi)
  · intro x _ y _ he
    simpa only [perm_invol] using congrArg (perm r a) he

theorem equal_groups (h : Layout n s) (hS : S ∈ candidates) (hT : T ∈ candidates) :
    (profileWords n s S).card = (profileWords n s T).card :=
  le_antisymm (group_le h hS hT) (group_le h hT hS)

def powers (n k : ℕ) : Table n k := fun i j => (i.val:ℤ)^j.val

theorem zero_iff : ZeroEvent (powers n k) x ↔ Order n (decode x) k := by
  have eq (t : Fin k) : output (powers n k) x t = moment n (decode x) t := by
    rw [moment, ← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro i _
    simp [powers,decode]
  exact ⟨fun h t ht => (eq ⟨t,ht⟩).symm.trans (h _),
    fun h t => (eq t).trans (h _ t.isLt)⟩

def solutions (n k : ℕ) := univ.filter (fun x => ZeroEvent (powers n k) x)

theorem total_le (h : Layout n s) (hT : T ∈ candidates) :
    (solutions n (28*s+4)).card ≤ 4 * (profileWords n s T).card := by
  have sub : solutions n (28*s+4) ⊆ candidates.biUnion (profileWords n s) := by
    intro x hx
    have ho := zero_iff.mp (mem_filter.mp hx).2
    obtain ⟨S,⟨hS,hr⟩,_⟩ := read_unique h (signs_decode x) ho
    exact mem_biUnion.mpr ⟨S,hS,mem_profileWords.mpr ⟨ho,hr⟩⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  have e := sum_le_card_nsmul candidates (fun S => (profileWords n s S).card)
    (profileWords n s T).card (fun _ hS => group_le h hS hT)
  simpa only [candidates_card, smul_eq_mul] using e

theorem atom {w : Bias n} (hw : ∀ i, |w i| ≤ 3/4) (x : Sample n) :
    weight w x ≤ (7/8:ℝ)^n := by
  calc
    _ ≤ ∏ _i : Fin n, (7/8:ℝ) := by
      exact prod_le_prod
        (fun i _ => tilt_nonneg ((hw i).trans (by norm_num)) _)
        (fun i _ => by
          obtain ⟨hl,hu⟩ := abs_le.mp (hw i)
          cases x i <;> norm_num [tilt,sign] <;> linarith)
    _ = _ := by rw [prod_const,card_univ,Fintype.card_fin]

theorem probability_le {w : Bias n} (hw : ∀ i, |w i| ≤ 3/4) (k : ℕ) :
    probability (powers n k) w ≤ ((solutions n k).card : ℝ) * (7/8:ℝ)^n := by
  rw [probability, ← sum_filter]
  exact (sum_le_card_nsmul (solutions n k) (weight w) ((7/8:ℝ)^n)
    (fun x _ => atom hw x)).trans_eq (nsmul_eq_mul _ _)

theorem rate {d q : ℕ} (size : 6*(q+d+3) ≤ n) :
    (7/8:ℝ)^n * (8*2^d*2^q) ≤ 1 := by
  have P : 0 < (2:ℝ)^(q+d+3) := by positivity
  have N : (7/8:ℝ)^n ≤ ((1/2:ℝ)^(q+d+3)) := by
    refine (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 7/8) (by norm_num) size).trans ?_
    rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  rw [show (8:ℝ)*2^d*2^q = 2^(q+d+3) by rw [pow_add,pow_add]; ring]
  apply (mul_le_mul_of_nonneg_right N P.le).trans
  rw [← mul_pow]
  norm_num

theorem bound_count {q d M : ℕ} (hL : 2 ≤ L)
    (freq : L^k ≤ 2^d) (size : 6*(q+d+3) ≤ n)
    (lower : 1/2 * ((L:ℝ)^k)⁻¹ ≤ 4 * (M:ℝ) * (7/8:ℝ)^n) :
    2^q ≤ M := by
  have h : (0:ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have f : (L:ℝ)^k ≤ 2^d := by exact_mod_cast freq
  have H : 1 ≤ 8*(L:ℝ)^k*M*(7/8:ℝ)^n := by
    rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)] at lower
    linarith
  have J : (2:ℝ)^q ≤ M := by
    calc
      _ = 1 * (2:ℝ)^q := (one_mul _).symm
      _ ≤ 8*(L:ℝ)^k*M*(7/8:ℝ)^n * 2^q := by gcongr
      _ ≤ 8*(2:ℝ)^d*M*(7/8:ℝ)^n * 2^q := by gcongr
      _ = M * ((7/8:ℝ)^n * (8*2^d*2^q)) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) (rate size)
  exact_mod_cast J

/-- Each profile occurs at least 2^q times if the mode count is at most 2^d
and 6(q+d+3) ≤ n. The cube consists of actual words, without identifying
opposite or reversed signs. -/
theorem per_profile {q d : ℕ} {w : Bias n} {g : Rounding n (28*s+4) L}
    (h : Layout n s) (hL : 2 ≤ L) (hw : ∀ i, |w i| ≤ 3/4)
    (test : Test (powers n (28*s+4)) w g)
    (freq : L^(28*s+4) ≤ 2^d) (size : 6*(q+d+3) ≤ n) (hT : T ∈ candidates) :
    2^q ≤ (profileWords n s T).card := by
  obtain ⟨p,r⟩ := finite_fourier hL (by omega) test
  apply bound_count hL freq size
  refine ((r.trans p).trans (probability_le hw _)).trans ?_
  have card : ((solutions n (28*s+4)).card : ℝ) ≤ 4 * (profileWords n s T).card := by
    exact_mod_cast total_le h hT
  exact mul_le_mul_of_nonneg_right card (by positivity)

/-- The scale inequalities suffice for an exponential lower bound with
a fixed exponent, even with modulus n^(k+1). -/
theorem many {t : ℕ} {w : Bias n} {g : Rounding n (28*s+4) L}
    (h : Layout n s) (hL : 2 ≤ L) (hw : ∀ i, |w i| ≤ 3/4)
    (test : Test (powers n (28*s+4)) w g)
    (p : 0 < t) (lo : 2^(657000*t) ≤ n) (hi : n ≤ 2^(700000*t))
    (hk : 28*s+4+1 ≤ 2^(23*t)) (modulus : L ≤ n^(28*s+4+1))
    (hT : T ∈ candidates) : 2^(n/8) ≤ (profileWords n s T).card := by
  have two {a b : ℕ} (e : a ≤ b) : 2^a ≤ (2:ℕ)^b := Nat.pow_le_pow_right (by decide) e
  have A : 700000*t ≤ 2^(21*t) := by
    refine (Nat.mul_le_mul (by decide : 700000 ≤ 2^20)
      (Nat.lt_two_pow_self (n := t)).le).trans ?_
    rw [← pow_add]
    exact two (by omega)
  apply per_profile (d := 2^(67*t)) h hL hw test _ _ hT
  · refine (Nat.pow_le_pow_left (modulus.trans (Nat.pow_le_pow_left hi _)) _).trans ?_
    rw [← pow_mul,← pow_mul]
    apply two
    refine (Nat.mul_le_mul A (Nat.mul_le_mul hk ((Nat.le_succ _).trans hk))).trans ?_
    rw [← pow_add,← pow_add]
    exact two (by omega)
  · have B : 128 * 2^(67*t) ≤ n := by
      rw [show (128:ℕ) = 2^7 by decide, ← pow_add]
      exact (two (by omega)).trans lo
    have := Nat.two_pow_pos (67*t)
    omega

end
end Symmetry.Orbit
