import LocalXII.WidthBudget

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Inner
open XII SignReserve Filter
open scoped Classical
variable {n k d s : ℕ} {A δ : ℝ} {H : ℤ[X]} {W : ℝ[X]} {L G : ℤ[X]}

open Cost Resources Direct

/-- The input beyond k, n and the shared string is a remainder, a reflection
choice and the integral amount of slack. No coefficients of H or W are read. -/
def assemble (n k : ℕ) (L T : ℤ[X]) (mode : Option ℤ) (m : ℕ) :=
  let G := greatest L L.natDegree
  let O := Full.oracle (modulus n k) T G mode n (n-m) n
  pack n (localWord (XII.copies n k) L G L.natDegree n (length k) ((m:ℝ)/n) mode T O)

theorem constructed {c : ℕ} (h : Mild n k A) (p : StringAt k L)
    (test : XII.Common n k H W (1-allowance A n k)) {mode : Option ℤ} (sg : RightSign mode k)
    (bill : bench A n k L mode H c) :
    let R := assemble n k L (H %ₘ modulus n k) mode (paid A n k)
    XII.Littlewood n R ∧ XII.OrderEq k R ∧ R %ₘ modulus n k = H %ₘ modulus n k ∧
      WordSpec n R.coeff mode := by
  obtain ⟨toG,top⟩ := preserves h.toRange p (greatest_spec p.signed)
  have idF : layers (length k) (XII.copies n k) = modulus n k :=
    (covered h.toRange).finite_product.symm
  have z := bill.2.2.2.2.2.1
  let G := greatest L L.natDegree
  let T := H %ₘ modulus n k
  let O := Full.oracle (modulus n k) T G mode n (n-paid A n k) n
  let f := localWord (XII.copies n k) L G L.natDegree n (length k) (allowance A n k) mode T O
  let V := Full.fill refQuery refDet (modulus n k) T mode n (n-paid A n k) n
  rw [pack_back test.gradeZ,idF] at z
  change Realized (XII.copies n k) G (length k) n H.coeff V mode f _ at z
  change XII.Littlewood n (pack n f) ∧ XII.OrderEq k (pack n f) ∧
    pack n f %ₘ modulus n k = T ∧ WordSpec n (pack n f).coeff mode
  have ex := z.exactOrder
  rw [copies_one,pack_back test.gradeZ] at ex
  have eq := z.common.of_input (by rwa [idF]) (layers_monic _ _)
  have keep := z.keep
  rw [eq,idF,pack_back test.gradeZ] at keep
  refine ⟨⟨pack_width h.npos _,fun i hi => ?_⟩,ex test.order top sg,
    (XII.mod_eq_iff h.monic).mpr keep,?_⟩
  · rw [pack_coeff f hi]; exact z.bits i hi
  · have re := z.reflection
    cases mode with
    | none =>
      refine ⟨fun h => re.1 ?_,fun h => re.2 ?_⟩ <;>
        intro i hi <;> have t := h i hi <;>
          rwa [pack_coeff f hi,pack_coeff f (by omega)] at t
    | some σ =>
        intro i hi
        rw [pack_coeff f hi,pack_coeff f (by omega)]
        exact re i hi

end Inner

end
end LocalXII
