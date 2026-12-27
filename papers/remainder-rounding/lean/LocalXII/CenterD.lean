import LocalXII.Locality
import LocalXII.Frame
import LocalXII.MixKeep

namespace LocalXII
open Polynomial Finset SignReserve
noncomputable section

namespace Input
variable {n d : ℕ} {mode : Option ℤ} {σ : ℤ} {P Q H K : ℤ[X]} {W : ℝ[X]}

def seed (n : ℕ) (mode : Option ℤ) := pack (extent n mode) (fun _ => (1:ℤ))

def blank (n : ℕ) (mode : Option ℤ) := mix n (seed n mode) mode

def Valid (n : ℕ) (mode : Option ℤ) :=
  ∀ σ, mode = some σ → Bit σ ∧ Even n

theorem extent_le (n : ℕ) (mode : Option ℤ) : extent n mode ≤ n := by
  cases mode <;> simp [extent,Nat.div_le_self]

theorem extent_pos (hn : 0 < n) (ok : Valid n mode) : 0 < extent n mode := by
  cases mode with
  | none => exact hn
  | some σ =>
    obtain ⟨m,e⟩ := (ok _ rfl).2
    rw [extent]
    omega

theorem mix_add (n : ℕ) (mode : Option ℤ) (P Q : ℤ[X]) :
    mix n (P+Q) mode = mix n P mode + mix n Q mode := by
  cases mode
  · rfl
  · rw [mix,mix,mix,reflect_add]; ring

theorem left_read (fit : P.natDegree < extent n mode)
    (hi : d < extent n mode) : (mix n P mode).coeff d = P.coeff d := by
  cases mode with
  | none => rfl
  | some σ =>
    rw [extent] at fit hi
    rw [mix,coeff_add,coeff_C_mul,coeff_reflect,revAt_le (by omega),
      coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < n-1-d),mul_zero,add_zero]

theorem all_sites {M : ℕ → Prop} (ok : Valid n mode)
    (a : ∀ i < extent n mode, M i)
    (b : ∀ σ, mode = some σ → ∀ i < n/2, M (n-1-i)) : ∀ i < n, M i := by
  cases mode with
  | none => exact a
  | some σ =>
    intro i hi
    obtain ⟨v,e⟩ := (ok _ rfl).2
    by_cases h : i < n/2
    · exact a i h
    · simpa only [show n-1-(n-1-i)=i by omega] using b σ rfl (n-1-i) (by omega)

theorem split (hn : 0 < n) (ok : Valid n mode) (deg : H.natDegree < n)
    (re : law n H mode) :
    mix n (pack (extent n mode) H.coeff) mode = H := by
  let F := pack (extent n mode) H.coeff
  have fit : F.natDegree < extent n mode := pack_width (extent_pos hn ok) _
  have fit' := mix_deg (fit.trans_le (extent_le n mode)) mode
  have sym := (law_iff fit').mp (mix_fold n F (fun σ eq => (ok σ eq).1))
  have sym' := (law_iff deg).mp re
  have first : ∀ i < extent n mode, (mix n F mode).coeff i = H.coeff i :=
    fun i hi => (left_read fit hi).trans (pack_coeff _ hi)
  ext i
  by_cases hi : i < n
  · refine (all_sites ok first ?_) i hi
    intro σ eq j hj
    have left := first j (by rw [eq,extent]; exact hj)
    rw [sym σ eq j (by omega),left,sym' σ eq j (by omega)]
  · exact (coeff_eq_zero_of_natDegree_lt (fit'.trans_le (le_of_not_gt hi))).trans
      (coeff_eq_zero_of_natDegree_lt (deg.trans_le (le_of_not_gt hi))).symm

theorem blank_frame (hn : 0 < n) (fr : Frame n mode H W) :
    Frame n mode (blank n mode) W := by
  have fit : (seed n mode).natDegree < extent n mode := pack_width (extent_pos hn fr.valid) _
  have size : (blank n mode).natDegree < n := mix_deg (fit.trans_le (extent_le n mode)) mode
  have sym : law n (blank n mode) mode := mix_fold _ _ fr.unit
  refine ⟨fr.valid,size,fr.fitR,?_,sym,fr.foldR⟩
  have first : ∀ i < extent n mode, (blank n mode).coeff i = 1 :=
    fun i hi => (left_read fit hi).trans (pack_coeff (fun _ => (1:ℤ)) hi)
  refine all_sites (M:=fun i => (2:ℤ) ∣ (blank n mode).coeff i - 1) fr.valid
    (fun i hi => by dsimp only; rw [first i hi,sub_self]; exact dvd_zero _) ?_
  intro σ eq i hi
  rw [(law_iff size).mp sym σ eq i (by omega),first i (by rw [eq,extent]; exact hi),mul_one]
  rcases fr.unit σ eq with e|e <;> norm_num [e]

end Input

end
end LocalXII
