import LocalXII.Restore
import LocalXII.ColumnCut

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Direct
open SignReserve
open scoped Classical
open Input Eliminate
variable {P H V U L G T : ℤ[X]} {n d D m r : ℕ} {mode : Option ℤ}
def grid (P H : ℤ[X]) (n : ℕ) (mode : Option ℤ) : Sheet :=
  fun i => ⟨fun j => (((foldedColumn P n mode j).coeff i:ℤ):F),
    (((((H-blank n mode)%ₘ P).coeff i)/2:ℤ):F)⟩

def response (P V : ℤ[X]) (n : ℕ) (mode : Option ℤ) (i : ℕ) :=
  ∑ t ∈ range P.natDegree, V.coeff t * (foldedColumn P n mode t).coeff i

theorem form (P H V : ℤ[X]) (n i : ℕ) (mode : Option ℤ) :
    Eliminate.total (grid P H n mode i) P.natDegree (fun j => (V.coeff j:F)) =
      (response P V n mode i:F) := by
  simp only [Eliminate.total,grid,response,Int.cast_sum,Int.cast_mul]

theorem split_four (p t : ℤ) :
    (4:ℤ) ∣ p - 2*t ↔ 2 ∣ p ∧ (t:F) = ((p / 2:ℤ):F) := by
  rw [ZMod.intCast_eq_intCast_iff']
  norm_num
  omega

theorem binary_iff (P H V : ℤ[X]) (n : ℕ) (mode : Option ℤ) :
    System P H V n mode ↔
      (∀ i < P.natDegree, (2:ℤ) ∣ ((H-blank n mode)%ₘ P).coeff i) ∧
      Eliminate.Fits (grid P H n mode) P.natDegree P.natDegree (fun j => (V.coeff j:F)) := by
  unfold System Eliminate.Fits
  simp only [split_four,form,forall_and]
  rfl

def encode (m : ℕ) (x : Point) := pack m (fun i => ((x i).val:ℤ))

theorem encoded (x : Point) : Binary P (encode P.natDegree x) := by
  constructor
  · intro j hi
    rw [encode,Compression.site,if_neg (not_lt.mpr hi)]
  intro j
  rw [encode,Compression.site]
  split
  · have h : (x j).val < 2 := ZMod.val_lt _
    omega
  · exact Or.inl rfl

end Direct

end
end LocalXII
