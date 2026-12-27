import LocalXII.BlockD
import LocalXII.Spectrum
import XII.Modulus

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Inner
open XII SignReserve Filter
open scoped Classical
variable {n k d s : ℕ} {A δ : ℝ} {H : ℤ[X]} {W : ℝ[X]} {L G : ℤ[X]}

structure StringAt (k : ℕ) (L : ℤ[X]) : Prop where
  signed : Signed L L.natDegree
  small : L.natDegree ≤ length k
  keep : block k ∣ L

theorem block_top (hk : 0 < k) : (X-1:ℤ[X])^(k+1) ∣ block k :=
  layer_one (show 1 ≤ (2*k)^2 from Nat.pow_pos (by omega)) (fun _ => k+1)

theorem one_string (hk : 0 < k) : ∃ L, StringAt k L := by
  obtain ⟨Q,hq,le,hdiv,bits⟩ :=
    Arithmetic.collision (block_monic k) (block_units k) (block_room hk (block_degree hk))
  have p : Spec.Relation Q (k+1) := by
    refine ⟨hq,?_,(block_top hk).trans hdiv⟩
    intro i
    have := abs_le.mp (bits i)
    omega
  obtain ⟨J,i,e,hj,l,_⟩ := p.normal
  refine ⟨J,hj,l.trans le,?_⟩
  have cp : IsCoprime (block k) (X^i) := (layers_coprime (fun _ => k+1) ((2*k)^2)).pow_right
  apply cp.dvd_of_dvd_mul_left
  change block k ∣ X^i * J
  rcases e with e|e
  · exact e ▸ hdiv
  · exact dvd_neg.mp (e ▸ hdiv)

theorem span_small (hk : 0 < k) : 4*k ≤ (2*k)^2 := by nlinarith
theorem block_small (hk : 0 < k) : (2*k)^2 ≤ length k :=
  Nat.pow_le_pow_right (by omega) (by decide)

theorem covered (hr : XII.Range n k) : Supported (XII.copies n k) (length k) :=
  fun i gi => hr.cover i (lt_of_le_of_lt ((span_small hr.pos).trans (block_small hr.pos)) gi)

theorem block_enlarged (hr : XII.Range n k) : enlarged n k ∣ block k := by
  have p : Supported (XII.raised n k) ((2*k)^2) :=
    fun i gi => hr.support _ (lt_of_le_of_lt (span_small hr.pos) gi)
  rw [enlarged,p.finite_product,block,layers,layers]
  exact prod_dvd_prod_of_dvd _ _ fun i _ => pow_dvd_pow _ (hr.max i)

theorem StringAt.retain (h : StringAt k L) (c : GcdOf L L.natDegree G) :
    block k ∣ G := decreasing_retained (m:=fun _ => k+1) (D:=(2*k)^2)
      (fun _ _ _ _ => le_rfl) h.keep c

theorem preserves (hr : XII.Range n k) (h : StringAt k L) (c : GcdOf L L.natDegree G) :
    modulus n k ∣ G ∧ (X-1)^(k+1) ∣ G :=
  ⟨(hr.modulus_dvd.trans (block_enlarged hr)).trans (h.retain c),
    (block_top hr.pos).trans (h.retain c)⟩

end Inner

end
end LocalXII
