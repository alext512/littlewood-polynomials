import LocalXII.WidthRule

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Inner
open XII SignReserve Filter
open scoped Classical
variable {n k d s : ℕ} {A δ : ℝ} {H : ℤ[X]} {W : ℝ[X]} {L G : ℤ[X]}

open Cost Resources Direct

open Full
def Batch (c e : ℕ) := ∀ {D n d u a b : ℕ} {m : ℕ → ℕ} {L G : ℤ[X]}
      {A δ : ℝ} {mode : Option ℤ} {H : ℕ → ℤ} {W : ℕ → ℝ},
      Signed L d → GcdOf L d G → 2 ≤ D → d ≤ D → (layers D m).natDegree ≤ D →
      Offer m (LocalXII.spectrum G) D n A → Slack (layers D m) n H W mode δ →
      P₀ D*(A+logSlack δ) ≤ n*δ → Full.Form a b u δ → Bits u (pack n H %ₘ layers D m) →
      let B := (D+⌈δ⁻¹⌉₊+Spec.digits n+prefixCap D n u+2)^c
      FullLedger D n d u a b δ A mode m L G H B ∧
      linear n (D+n) (lpBits D n u) + n*B ≤ (D+n+u+2)^e

theorem some_batch : ∃ c e, Batch c e := Full.batch_output

def oneSite (c n k : ℕ) (A : ℝ) :=
  (length k + ⌈(allowance A n k)⁻¹⌉₊ + Spec.digits n +
    prefixCap (length k) n (mapBits (length k) n) + 2)^c

def total (c n k : ℕ) (A : ℝ) :=
  linear n (length k+n) (lpBits (length k) n (mapBits (length k) n)) + n*oneSite c n k A

def bench (A : ℝ) (n k : ℕ) (L : ℤ[X]) (mode : Option ℤ) (H : ℤ[X]) (c : ℕ) :=
  FullLedger (length k) n L.natDegree (mapBits (length k) n) (n-paid A n k) n (allowance A n k)
    (amplitude (XII.copies n k) n (length k)) mode (XII.copies n k) L (greatest L L.natDegree)
    H.coeff (oneSite c n k A)

theorem measured {c e : ℕ} (batch : Batch c e) (h : Mild n k A) (room : paid A n k ≤ n)
    (p : StringAt k L) (test : XII.Common n k H W (1-allowance A n k))
    {mode : Option ℤ} (pair : PairSpec n H.coeff W.coeff mode) :
    bench A n k L mode H c ∧ total c n k A ≤ (n+2)^(3*e) := by
  have g := greatest_spec p.signed
  have supp := (covered h.toRange).finite_product
  have idF : layers (length k) (XII.copies n k) = modulus n k := supp.symm
  have sz : (layers (length k) (XII.copies n k)).natDegree ≤ length k := by
    rw [idF]
    exact (natDegree_le_of_dvd (preserves h.toRange p g).1 g.monic.ne_zero).trans
      ((g.rank p.signed).2.trans p.small)
  have slack : Slack (layers (length k) (XII.copies n k)) n H.coeff W.coeff mode (allowance A n k) := by
    refine ⟨allowance_pos _ h.npos h.pos,allowance_one h.npos room,?_,?_,test.box,pair⟩
    · intro i hi
      obtain ⟨r,z⟩ := test.odd i hi
      exact ⟨r,by omega⟩
    · rw [pack_back test.gradeZ,pack_back test.gradeR,idF]
      exact test.agree
  obtain ⟨ledger,work⟩ := batch p.signed g (length_two h.pos) p.small sz
    (offer_all _ _ _ _) slack (paid_size h) (encoded h.npos room)
    (short_test h.npos (products _ sz) slack)
  rw [pow_mul]
  exact ⟨ledger,work.trans (Nat.pow_le_pow_left (input_size h room) e)⟩

end Inner

end
end LocalXII
