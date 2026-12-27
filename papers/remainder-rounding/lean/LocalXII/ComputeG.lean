import LocalXII.ReadRelation

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Direct
open SignReserve Schedule Compression
open scoped Classical
variable {P H L G T : ℤ[X]} {A B E : ℝ[X]} {n d D m' r s k : ℕ} {mode : Option ℤ}
  {m g : ℕ → ℕ} {bad : Option ℂ}

theorem prime_between (p : 0 < d) :
    (firstPrime d).Prime ∧ d < firstPrime d ∧ firstPrime d ≤ 2*d := by
  obtain ⟨q,pr,lo,hi⟩ := Nat.exists_prime_lt_and_le_two_mul d p.ne'
  obtain ⟨u,v,w⟩ := firstPrime_spec pr lo hi
  exact ⟨u,v,w.trans hi⟩

def compute (Q : Query) (F : DetZ) (L : ℤ[X]) (d : ℕ) :=
  let f := inputRow (data L d)
  let r := discover Q f d
  let b := recoverLow Q F f d r
  X^r + pack r (fun i => if h : i < r then b ⟨i,h⟩ else 0)

theorem compute_eq {Q : Query} {F : DetZ} (h : Signed L d) (c : GcdOf L d G)
    (cq : ExactQuery Q) (cf : ExactDet F) : compute Q F L d = G := by
  obtain ⟨pr,lo,-⟩ := prime_between h.pos
  let assemble (f : ℕ → ℤ) (r : ℕ) := X^r + pack r (fun i =>
    if h : i < r then recoverLow Q F f d r ⟨i,h⟩ else 0)
  change assemble (inputRow (data L d)) (discover Q (inputRow (data L d)) d) = G
  rw [inputRow_eq h,discover_exact h c pr lo cq]
  unfold assemble
  rw [low_exact h c pr lo cq cf]
  ext i
  rw [coeff_add,coeff_X_pow,Compression.site]
  rcases lt_trichotomy i G.natDegree with l|e|g
  · simp [l,l.ne,l.ne']
  · subst i
    simp [c.monic.coeff_natDegree]
  · simp [not_lt.mpr g.le,g.ne,g.ne',coeff_eq_zero_of_natDegree_lt g]

def greatest (L : ℤ[X]) (d : ℕ) := compute refQuery refDet L d

theorem greatest_spec (h : Signed L d) : GcdOf L d (greatest L d) := by
  obtain ⟨G,c,-⟩ := h.gcd
  rwa [greatest,compute_eq h c refQuery_exact refDet_exact]

def multiplicity (G : ℤ[X]) (s : ℕ) :=
  ((range (G.natDegree+1)).filter fun j =>
    G %ₘ (cyclotomic s ℤ)^j = 0).sup id

theorem multiplicity_eq (mon : G.Monic) (hs : 0 < s) :
    multiplicity G s = LocalXII.spectrum G s := by
  let t := LocalXII.spectrum G s
  have div : cyclotomic s ℤ ^ t ∣ G := by
    exact dvd_trans (dvd_prod_of_mem (fun j => (cyclotomic j ℤ)^(LocalXII.spectrum G j)) (mem_Icc.mpr ⟨hs,le_rfl⟩)) (spectrum_dvd G s)
  have le : t ≤ G.natDegree := by
    have bd := natDegree_le_of_dvd div mon.ne_zero
    rw [natDegree_pow,natDegree_cyclotomic] at bd
    exact (Nat.le_mul_of_pos_right _ (Nat.totient_pos.mpr hs)).trans bd
  refine le_antisymm (Finset.sup_le fun j hj => within_spectrum mon hs ?_) (le_sup (f:=id) ?_)
  · exact (modByMonic_eq_zero_iff_dvd ((cyclotomic.monic s ℤ).pow j)).mp (mem_filter.mp hj).2
  · exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ.mpr le),
      (modByMonic_eq_zero_iff_dvd ((cyclotomic.monic s ℤ).pow _)).mpr div⟩

end Direct

end
end LocalXII
