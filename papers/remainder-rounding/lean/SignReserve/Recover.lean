import SignReserve.PinRank

namespace SignReserve
open Finset

abbrev DetZ := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], (ι → ι → ℤ) → ℤ

def ExactDet (D : DetZ) :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (A : ι → ι → ℤ), D ι A = (Matrix.of A).det

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {A : ι → κ → ℤ} {y : κ → ℤ} {D : DetZ}

def recover (D : DetZ) (A : ι → κ → ℤ) (y : κ → ℤ) (i : ι) : ℚ :=
  let U := fun k j => ∑ l, A k l * A j l
  let v := fun j => ∑ l, y l * A j l
  (D ι (Function.update U i v):ℚ) / (D ι U:ℚ)

theorem recover_exact (d : ExactDet D) (ind : Independent A)
    {f : ι → ℝ} (eq : ∀ j, productRow A f j = y j) (i : ι) :
    (recover D A y i : ℝ) = f i := by
  let U : Matrix ι ι ℤ := Matrix.of fun k j => innerZ (A k) (A j)
  let v := fun j => innerZ y (A j)
  have he (j) : ∑ k, f k * (U k j:ℝ) = v j := by
    change ∑ k, f k * (innerZ (A k) (A j):ℝ) = (innerZ y (A j) : ℝ)
    rw [product_inner]
    simp only [eq,innerZ,Int.cast_sum,Int.cast_mul]
  have det := square_det (A:=realMatrix U) (gram_independent ind)
  have e : (U.updateRow i v).map (fun x => (x:ℝ)) =
        (realMatrix U).updateRow i (∑ j, f j • (realMatrix U) j) := by
    ext k j
    by_cases h : k = i
    · subst k
      simp only [Matrix.map_apply,Matrix.updateRow_self,sum_apply,Pi.smul_apply,smul_eq_mul]
      exact (he j).symm
    · simp [realMatrix,Matrix.updateRow,h,Function.update_of_ne h]
  simp only [recover,d ι _,Rat.cast_div,Rat.cast_intCast]
  change ((U.updateRow i v).det:ℝ) / (U.det:ℝ) = f i
  unfold realMatrix at det
  rw [Int.cast_det,Int.cast_det,e,div_eq_iff det]
  exact (realMatrix U).det_updateRow_sum i f

variable [DecidableEq κ] {B : Finset ι} {Q : Query} {keys : List ι}

/-- From one bit per proposed constraint, return exact rationals in a single
pinned system. The determinant order is the original number of variables. -/
def solve (Q : Query) (D : DetZ) (B : Finset ι) (A : ι → κ → ℤ) (y : κ → ℤ)
    (keys : List ι) : ι → ℚ :=
  let p := selectPins Q B A y keys
  recover D (pinRows A p) (pinRhs y p)

theorem solve_spec (q : ExactQuery Q) (d : ExactDet D) (all : ∀ i, i ∈ keys)
    (feas : ∃ f, Mixed B A y f) :
    let z := fun i => (solve Q D B A y keys i : ℝ)
    Mixed B A y z ∧ (movable B z).card ≤ Fintype.card κ ∧
      ∀ b : ℕ, (∀ i j, |A i j| ≤ 2^b) → (∀ j, |y j| ≤ 2^b) →
      Short (pointBits (Fintype.card ι) (Fintype.card κ) b) z := by
  intro z
  have ma := select_maximal q feas all
  obtain ⟨f,ok,e⟩ := ma.1
  have az : z = f := funext (recover_exact d ma.rank (agrees_iff.mpr ⟨ok,e⟩).2)
  rw [az]
  exact ⟨ok,locked_count (ma.locked e),ma.short ok e⟩

end SignReserve
