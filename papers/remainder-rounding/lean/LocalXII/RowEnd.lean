import LocalXII.RowBoundary
import LocalXII.Rows

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Boundary
open SignReserve

def countG := (X-C 1:ℤ[X])

theorem arbitrary_sets (m : ℕ) :
    ∃ n : ℕ, m < n ∧
      (∃ f, Realized (fun _ => 0) countG 2 n (fun _ => 1) (fun _ => 0) none f
        (allowanceD 2 2 1)) ∧
      ∀ f : ℕ → ℤ, (∀ i < n, Bit (f i)) →
        ∃ (u : Form countG) (S : Finset ℕ), Bounded countG n u ∧ S ⊆ range n ∧
          allowanceD 2 2 1 < |∑ i ∈ S, u (vec countG i) * ((f i:ℝ)-0)| := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max (m:ℝ) (2 * allowanceD 2 2 1))
  have large := (max_lt_iff.mp hn).2
  have fit : P₀ 2 * (2+logSlack 1) ≤ n * (1:ℝ) := by
    rw [mul_one]
    rw [allowanceD,div_one] at large
    have := Nat.cast_nonneg (α:=ℝ) n
    linarith
  refine ⟨n,by exact_mod_cast (max_lt_iff.mp hn).1,
    theorem_four count_pair.1 count_pair.2 le_rfl (by decide)
      (blank_offer countG n) (blank_slack n) fit,?_⟩
  intro f bits
  obtain ⟨S,hs,cost⟩ := subset bits large
  let u := readRow countG (fun _ => 1)
  have e (i : ℕ) : u (vec countG i) = 1 :=
    periodic_row count_pair.1 count_pair.2 (s:=1) (u:=fun _ => 1)
      (by rw [pow_one,map_one]) (fun _ => rfl) i
  exact ⟨u,S,fun i _ => by rw [e]; norm_num,hs,
    by simpa only [e,sub_zero,one_mul] using cost⟩

end Boundary

end
end LocalXII
