import LocalXII.StringD
import LocalXII.WindowD
import LocalXII.TheoremD
import XII.Average

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Inner
open XII SignReserve Filter
open scoped Classical
variable {n k d s : ℕ} {A δ : ℝ} {H : ℤ[X]} {W : ℝ[X]} {L G : ℤ[X]}

theorem passing (h : Mild n k A) (room : paid A n k ≤ n)
    (p : StringAt k L) (test : XII.Common n k H W (1-allowance A n k))
    {mode : Option ℤ} (pair : PairSpec n H.coeff W.coeff mode) (sg : RightSign mode k) :
    ∃ G R : ℤ[X], GcdOf L L.natDegree G ∧ XII.Littlewood n R ∧ XII.OrderEq k R ∧
      R %ₘ modulus n k = H %ₘ modulus n k ∧ WordSpec n R.coeff mode ∧
      Discrepancy G n W.coeff R.coeff
        (allowanceD (length k) (amplitude (XII.copies n k) n (length k)) (allowance A n k)) := by
  obtain ⟨G,c,_⟩ := p.signed.gcd
  obtain ⟨toG,top⟩ := preserves h.toRange p c
  have supp := (covered h.toRange).finite_product
  have idF : layers (length k) (XII.copies n k) = modulus n k := supp.symm
  have slack : Slack (layers (length k) (XII.copies n k)) n H.coeff W.coeff mode (allowance A n k) := by
    refine ⟨allowance_pos _ h.npos h.pos,allowance_one h.npos room,?_,?_,test.box,pair⟩
    · intro i hi
      obtain ⟨r,e⟩ := test.odd i hi
      exact ⟨r,by omega⟩
    · rw [pack_back test.gradeZ,pack_back test.gradeR,idF]
      exact test.agree
  obtain ⟨f,z⟩ := theorem_four p.signed c (length_two h.pos) p.small
    (offer_all _ _ _ _) slack (paid_size h)
  have ex := z.exactOrder
  rw [copies_one,pack_back test.gradeZ] at ex
  have eq := z.common.of_input (by rwa [idF]) (layers_monic _ _)
  have keep := z.keep
  rw [eq,idF,pack_back test.gradeZ] at keep
  refine ⟨G,pack n f,c,⟨pack_width h.npos _,fun i hi => ?_⟩,ex test.order top sg,
    (XII.mod_eq_iff h.monic).mpr keep,?_,?_⟩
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
  · intro u hu i j hij hj
    refine le_trans (le_of_eq ?_) (z.rows u hu i j hij hj)
    congr 1
    refine sum_congr rfl fun t ht => ?_
    rw [pack_coeff f ((mem_Ico.mp ht).2.trans_le hj)]

theorem final_pass (h : Mild n k A) (even : Even n) (room : paid A n k ≤ n)
    (p : StringAt k L) (test : XII.Common n k H W (1-allowance A n k))
    {r : Bool} (hr : Meets r n k H.coeff) :
    ∃ G R : ℤ[X], GcdOf L L.natDegree G ∧ XII.Littlewood n R ∧ XII.OrderEq k R ∧
      R %ₘ modulus n k = H %ₘ modulus n k ∧
      (if r then Mirror n k R.coeff else XII.Neither n R) := by
  cases r with
  | false =>
    obtain ⟨G,R,c,hR,e,kp,ref,_⟩ := passing h room p test (mode:=none) trivial
      (fun _ z => nomatch z)
    exact ⟨G,R,c,hR,e,kp,ref⟩
  | true =>
    have sym := hr rfl
    obtain ⟨t,re⟩ := test.symmetrize h.toRange sym
    have unit : Bit ((-1:ℤ)^k) := by
      rcases Nat.even_or_odd k with q|q
      · exact Or.inl q.neg_one_pow
      · exact Or.inr q.neg_one_pow
    obtain ⟨G,R,c,hR,e,kp,ref,_⟩ := passing h room p t (mode:=some ((-1:ℤ)^k))
      ⟨unit,even,sym,re⟩ (fun _ z => (Option.some.inj z).symm)
    exact ⟨G,R,c,hR,e,kp,ref⟩

end Inner

end
end LocalXII
