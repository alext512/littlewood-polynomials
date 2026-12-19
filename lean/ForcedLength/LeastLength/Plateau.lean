import LeastLength.OddPart

namespace LeastLength
open Finset

/-! The two logarithmic equalities of (28) have different jobs.
One gives the compulsory divisor at n, the other supplies the
first-missing bound on the smaller side of the plateau. -/

variable {k m n : ℕ} {x : ℝ}

theorem downward {r : Row} (h : r ∈ below x) {b : ℕ} (hb : 0 < b) (le : b ≤ r.2) :
    (r.1,b) ∈ below x := by
  obtain ⟨hr,lt⟩ := mem_below.mp h
  have v : Valid (r.1,b) := ⟨hr.1,hr.2.1,hb⟩
  have phle : ph (r.1,b) ≤ ph r := tower hr.1 hb le
  refine mem_below.mpr ⟨v,lt_of_le_of_lt ?_ lt⟩
  exact div_le_div_of_nonneg_right (by exact_mod_cast phle) hr.weight_pos.le

theorem divides_product {r : Row} (h : r ∈ below x) :
    power r ∣ factors (below x) := by
  have v := (mem_below.mp h).1
  exact whole_power (fun _ hi => (mem_below.mp hi).1) v.1 (fun _ hb le => downward h hb le)

theorem read_equal (hm : 0 < m) (eq : Real.log m = minus x) :
    m = factors (below x) := by
  have h : ∀ i ∈ below x, Valid i := fun _ hi => (mem_below.mp hi).1
  have a : 0 < (m : ℝ) := by exact_mod_cast hm
  have b : 0 < (factors (below x) : ℝ) := by exact_mod_cast factors_pos h
  have d : Real.log m = Real.log (factors (below x)) := eq.trans (log_factors h).symm
  have e := (Real.log_injOn_pos (Set.mem_Ioi.mpr a) (Set.mem_Ioi.mpr b)) d
  exact_mod_cast e

theorem read_first (hk : 0 < k) (hm : 0 < m) (hn : 1 < n) :
    Real.log m = minus (k / Real.log n) ↔ m = forced k n := by
  constructor
  · intro eq
    rw [forced, all_basket hk hn]
    exact read_equal hm eq
  · intro eq
    rw [eq, full_cost hk hn]

theorem missing_bound (k : ℕ) (hm : 0 < m) (hx : 0 < x)
    (eq : Real.log m = minus (k/x)) : ceilingLaw k m x := by
  intro p hp hp2
  apply le_of_not_gt
  intro high
  have h := (strict_cross k (missing_valid m hp hp2) hx).mp high
  have d := divides_product (mem_below.mpr ⟨missing_valid m hp hp2,h⟩)
  have he := read_equal hm eq
  exact (first_missing hm hp).1 (he.symm ▸ d : power (missing m p) ∣ m)

theorem graph_bounds (hk : 0 < k) (hm : 0 < m) (test : m = forced k (candidate k m)) :
    mu k ≤ Real.log (candidate k m) ∧ Real.log m ≤ mu k := by
  have a := candidate_gt hk hm
  have e := (read_first hk hm a).mpr test
  have l : m ≤ candidate k m := Nat.le_mul_of_pos_left _ (U_pos k)
  have d : Real.log m ≤ Real.log (candidate k m) :=
    Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast l)
  have h := (criterion hk (log_two_pos.trans_le (log_floor a))).mpr (e ▸ d)
  refine ⟨h,?_⟩
  rw [e]
  exact (ordered (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mu_pos hk) h)).trans
    (completed hk).1

theorem plateau (hk : 0 < k) (hm : 0 < m) {C : ℝ}
    (scale : mu k ≤ Real.log (candidate k m) - Real.log k + C)
    (e : Real.log m = minus (k / Real.log (candidate k m)))
    (f : Real.log m = minus (k / mu k)) :
    m = forced k (candidate k m) ∧
      ceilingLaw k (candidate k m) (Real.log (candidate k m) - Real.log k + C) := by
  refine ⟨(read_first hk hm (candidate_gt hk hm)).mp e,(scaling k hm _).mpr ?_⟩
  intro p hp hp2
  exact (missing_bound k hm (mu_pos hk) f p hp hp2).trans scale

end LeastLength
