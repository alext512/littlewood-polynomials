import LocalXII.DecodeTable
import LocalXII.NoString

namespace LocalXII
open Polynomial Finset Arithmetic
noncomputable section

namespace Spec
namespace Decoder
variable {u h i j : ℕ}

def rankSearch (k : ℕ) :=
  ((range (2*k+4)).filter (fun j => pairCount j < k+1)).card

theorem rankSearch_eq (k : ℕ) : rankSearch k = leastRank k := by
  have sm : leastRank k ≤ 2*k+3 := Nat.find_min' (enough_pairs k)
    (show k+1 ≤ pairCount (2*k+3) by
      unfold pairCount
      rw [show 2*k+3-1=2*k+2 by omega,Nat.le_div_iff_mul_le (by decide)]
      nlinarith)
  have both : (range (2*k+4)).filter (fun j => pairCount j < k+1) =
      range (leastRank k) := by
    ext j
    rw [mem_filter,mem_range,mem_range]
    constructor
    · rintro ⟨_,small⟩
      by_contra! h
      have m : pairCount (leastRank k) ≤ pairCount j :=
        Nat.div_le_div_right (Nat.mul_le_mul h (Nat.sub_le_sub_right h _))
      exact not_le.mpr small ((rank_ok k).trans m)
    · intro lt
      exact ⟨by omega,lt_of_not_ge (Nat.find_min (enough_pairs k) lt)⟩
  rw [rankSearch,both,card_range]

def build (k : ℕ) := table (rankSearch k)

theorem build_eq (k : ℕ) : build k = alternating (leastRank k) := by
  rw [build,rankSearch_eq,table_eq (rank_pos _)]

theorem fit (p : 0 < u) (j : ℕ) :
    (∀ i, line u j i < u) ∧ (∀ i : Fin u, u^i.val ≤ u^u) ∧
    (∑ i : Fin u, u^i.val*line u j i) < u^u ∧ |slot u j| ≤ 1 := by
  refine ⟨fun _ => Nat.mod_lt _ p,fun i => Nat.pow_le_pow_right p i.isLt.le,?_,?_⟩
  · have g := low_bound (digit u j) p (fun _ => Nat.mod_lt _ p) u
    rw [lowCode,← Fin.sum_univ_eq_sum_range] at g
    exact g
  · rw [read p]
    rcases thin p j with t|t|t <;> rw [t] <;> decide

/-- Count tests of the rank threshold, digit divisions, code terms, ordered
pair comparisons and inversion sign factors, reading each slot separately. -/
def work (k : ℕ) :=
  let v := rankSearch k
  2*k+4 + ∑ _j ∈ range (v^v),
    (3*v + Fintype.card (Fin v × Fin v) + ∑ a : Fin v, (Iio a).card)

theorem work_le (k : ℕ) :
    work k ≤ 10*(leastRank k ^ leastRank k)^3 := by
  let v := leastRank k
  let z := v^v
  have p := rank_pos k
  have top : v ≤ z := Nat.le_self_pow p.ne' _
  have ge : 0 < z := p.trans_le top
  have kum : k+1 ≤ z^2 :=
    (rank_ok k).trans ((Nat.div_le_self _ 2).trans (by
      change v*(v-1) ≤ z^2
      rw [sq]
      exact Nat.mul_le_mul top ((Nat.sub_le _ _).trans top)))
  have cmp : (∑ a : Fin v, (Iio a).card) ≤ v*v := by
    calc
      _ ≤ ∑ _a : Fin v, v := sum_le_sum fun i _ =>
        (card_le_univ _).trans (by simp)
      _ = v*v := by simp
  rw [work,rankSearch_eq]
  simp only [Fintype.card_prod,Fintype.card_fin,sum_const,card_range,smul_eq_mul]
  change 2*k+4+z*(3*v+v*v+∑ a : Fin v, (Iio a).card) ≤ 10*z^3
  have x : v*v ≤ z^2 := by rw [sq]; exact Nat.mul_le_mul top top
  have y : v ≤ z^2 := top.trans (Nat.le_self_pow (by decide) _)
  have g : 3*v+v*v+(∑ a : Fin v, (Iio a).card) ≤ 5*z^2 := by omega
  nlinarith [Nat.mul_le_mul_left z g,Nat.pow_le_pow_right ge (by decide : 2 ≤ 3)]

end Decoder
end Spec

end
end LocalXII
