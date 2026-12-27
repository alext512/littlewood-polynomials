import LocalXII.ComputeG

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Direct
open SignReserve Schedule Compression
open scoped Classical
variable {P H L G T : ℤ[X]} {A B E : ℝ[X]} {n d D m' r s k : ℕ} {mode : Option ℤ}
  {m g : ℕ → ℕ} {bad : Option ℂ}

def room (d : ℕ) (δ : ℝ) : ℕ := 8 * supportBase d ^ 80 * ⌈δ⁻¹⌉₊^2

theorem room_bounds {δ : ℝ} (pos : 0 < δ) :
    4*(supportBase d:ℝ)^80*logSlack δ/δ ≤ room d δ := by
  have lg : logSlack δ ≤ 2*δ⁻¹ := by
    rw [logSlack,div_eq_mul_inv]
    have := Real.log_le_sub_one_of_pos (show 0 < 2 * δ⁻¹ by positivity)
    linarith
  calc
    _ ≤ 4*(supportBase d:ℝ)^80*(2*δ⁻¹)/δ := by gcongr
    _ = 8*(supportBase d:ℝ)^80*(δ⁻¹)^2 := by rw [div_eq_mul_inv]; ring
    _ ≤ room d δ := by unfold room; push_cast; gcongr; exact Nat.le_ceil _

def logWidth (d : ℕ) (δ : ℝ) :=
  let t := Nat.log 2 (room d δ)+1
  (insert t ((range t).filter fun j => WidthTest d (firstPrime d) (2^j) δ)).min'
    ⟨_,mem_insert_self ..⟩

def width (d : ℕ) (δ : ℝ) := 2 ^ logWidth d δ

theorem logWidth_spec {δ : ℝ} (hd : 0 < d) (p : 0 < δ) (u : δ ≤ 1) :
    let j := logWidth d δ
    j ≤ Nat.log 2 (room d δ) ∧ WidthTest d (firstPrime d) (2^j) δ ∧
    (∀ i < j, ¬WidthTest d (firstPrime d) (2^i) δ) ∧
    Sizes d (firstPrime d) (width d δ) δ ∧
    (width d δ:ℝ) ≤ 4*(supportBase d:ℝ)^80*logSlack δ/δ := by
  obtain ⟨q,hq,bq⟩ := prime_between hd
  obtain ⟨j,h,e,sz,cap⟩ := first_width (d:=d) (q:=firstPrime d) (δ:=δ) ⟨hd,q,hq,bq,p,u⟩
  have bound : 2^j ≤ room d δ := by exact_mod_cast cap.trans (room_bounds p)
  have bj := Nat.le_log_of_pow_le (by decide : 1 < 2) bound
  let t := Nat.log 2 (room d δ) + 1
  let r := (range t).filter fun j => WidthTest d (firstPrime d) (2^j) δ
  have le : logWidth d δ ≤ j := min'_le (insert t r) _ (mem_insert_of_mem
    (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ.mpr bj),h⟩))
  have ge : j ≤ logWidth d δ := by
    have mem : logWidth d δ ∈ insert t r := min'_mem _ _
    rcases mem_insert.mp mem with z|z
    · exact z ▸ Nat.le_succ_of_le bj
    · exact le_of_not_gt fun gt => e _ gt (mem_filter.mp z).2
  simp only [width,le_antisymm le ge]
  exact ⟨bj,h,e,sz,cap⟩

end Direct

end
end LocalXII
