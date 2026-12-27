import LocalXII.Outgoing

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Cost
open SignReserve Schedule Compression
open scoped Classical
variable {n d s j D u v q b : ℕ} {m g : ℕ → ℕ} {mode : Option ℤ}
  {L P G T : ℤ[X]} {A B W : ℝ[X]} {x y : ℝ}
open Input
variable {U V J : ℤ[X]} {a : Data}
theorem unpack {ι : Type} {f : ι → ℝ} (h : SignReserve.Short b f) :
    ∃ r : ℕ, 0 < r ∧ r ≤ 2^b ∧ ∀ i, Whole r (f i) := by
  obtain ⟨t,ne,le,h⟩ := h
  refine ⟨t.natAbs,Int.natAbs_pos.mpr ne,by
    apply Int.ofNat_le.mp
    rw [Int.natCast_natAbs]
    exact_mod_cast le,?_⟩
  intro i
  obtain ⟨z,_,e⟩ := h i
  by_cases p : 0 ≤ t
  · exact ⟨z,by rw [e,Nat.cast_natAbs,abs_of_nonneg p,mul_comm]⟩
  · exact ⟨-z,by rw [Int.cast_neg,e,Nat.cast_natAbs,
      abs_of_neg (lt_of_not_ge p),Int.cast_neg,neg_mul,mul_comm]⟩

theorem update_cost (p : Signed L d) (c : GcdOf L d G) (le : d ≤ D)
    (red : Reduced n D a) (long : 100*D^7 ≤ n) (cut : b ≤ n) (h : StoredQ D n mode a u v q)
    {r : ℕ} {f : Vec G} (price : SignReserve.Short r f) :
    SignReserve.Short (max r (u+mapBits D n)+1+(r+v)) (update G mode a n D b f) := by
  obtain ⟨t,pos,sm,all⟩ := unpack price
  obtain ⟨int,ht⟩ := h.read_bits p c le red long cut
  refine written (Nat.mul_pos pos h.pos)
    (by rw [pow_add]; exact Nat.mul_le_mul sm h.budget) ?_ ?_
  · intro i
    exact cost_add ((price.bound i).trans (cheaper (le_max_left _ _)))
      ((ht i.val).trans (cheaper (le_max_right _ _)))
  intro i
  exact ((all i).offset _).add ((int i.val).dilate _)

def planBits (b D n : ℕ) := recordBits (b+mapBits D n) D n

theorem plan_encoded (h : Signed L d) (c : GcdOf L d G) (dd : d ≤ D)
    (val : ∀ σ, mode = some σ → Bit σ) (long : 100*D^7 ≤ n)
    (size : T.natDegree ≤ n) (z : Bits b T) {p : Vec G} (hr : SignReserve.Short b p)
    (red : Reduced n D a) (plan : Plan m n D mode G T p a) :
    ∃ q, StoredQ D n mode a (planBits b D n) (b+shiftBits D n) q := by
  obtain ⟨t,pos,cap,u⟩ := unpack hr
  obtain ⟨p1,c1,k⟩ := local_denominator c.monic (h.pos.trans_le dd) long u plan red
  exact ⟨_,plan_cost h c dd val long size z hr.bound red plan,Nat.mul_pos pos p1,
    by rw [pow_add]; exact Nat.mul_le_mul cap c1,k⟩

end Cost

end
end LocalXII
