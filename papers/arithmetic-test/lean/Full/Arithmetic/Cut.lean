import Arithmetic.Filter

/-! A modulus retaining exactly the indicated root orders. Omitted
orders are odd primes and are coprime to this modulus. -/
namespace Arithmetic
open Polynomial Finset
open scoped Classical
noncomputable section

structure Cut (s t : Finset ℕ) (L : ℕ) : Prop where
  sub : t ⊆ s
  keep : ∀ d ∈ t, d ∣ L
  remove : ∀ p ∈ s, p ∉ t → Lone p s ∧ ¬p ∣ L

variable {m k d p L : ℕ} {s t : Finset ℕ} {z w : ℂ}

theorem node_iff (hz : z ∈ nodes s) :
    z ∈ nodes t ↔ orderOf z ∈ insert 1 t := by
  refine ⟨fun h => (node_root h).1,fun h => ?_⟩
  exact mem_nodes.mpr ⟨_,h,(node_root hz).2⟩

theorem node_removed (hz : z ∈ nodes s) (hn : z ∉ nodes t) :
    orderOf z ∈ s ∧ orderOf z ∉ t ∧ orderOf z ≠ 1 := by
  have hh := mt (node_iff hz).mpr hn
  simp only [mem_insert,not_or] at hh
  exact ⟨(mem_insert.mp (node_root hz).1).resolve_left hh.1,hh.2,hh.1⟩

theorem Cut.removed (hc : Cut s t L) (hz : z ∈ nodes s) (hn : z ∉ nodes t) :
    Lone (orderOf z) s ∧ ¬orderOf z ∣ L :=
  hc.remove _ (node_removed hz hn).1 (node_removed hz hn).2.1

theorem Cut.fixed (hc : Cut s t L) (hz : z ∈ nodes t) : z^L = 1 := by
  rw [← orderOf_dvd_iff_pow_eq_one]
  rcases mem_insert.mp (node_root hz).1 with h|h
  · rw [h]; exact one_dvd _
  · exact hc.keep _ h

theorem Cut.distinct (hc : Cut s t L) (hz : z ∈ nodes s) (hn : z ∉ nodes t)
    (hw : w ∈ nodes s) (hne : w ≠ z) : w^L ≠ z^L := by
  obtain ⟨hp,hd⟩ := hc.removed hz hn
  intro he
  have hu : w ∉ nodes t := by
    intro h
    exact hd (orderOf_dvd_iff_pow_eq_one.mpr (he.symm.trans (hc.fixed h)))
  obtain ⟨hq,hq'⟩ := hc.removed hw hu
  have hz' := hp.prime.coprime_iff_not_dvd.mpr hd
  have hw' := hq.prime.coprime_iff_not_dvd.mpr hq'
  have ha := (node_root hw).2.2.pow_of_coprime L hw'.symm
  rw [he] at ha
  have hb := ha.unique ((node_root hz).2.2.pow_of_coprime L hz'.symm)
  have heq : (w/z)^orderOf z = 1 := by
    rw [div_pow,← hb,(node_root hw).2.2.pow_eq_one,hb,(node_root hz).2.2.pow_eq_one,div_one]
  have h0 := unit_ne (node_unit hz)
  have heq' : (w/z)^L = 1 := by rw [div_pow,he,div_self (pow_ne_zero _ h0)]
  have he1 : orderOf (w/z) ∣ 1 := by
    rw [← hz']
    exact Nat.dvd_gcd (orderOf_dvd_iff_pow_eq_one.mpr heq) (orderOf_dvd_iff_pow_eq_one.mpr heq')
  have := orderOf_dvd_iff_pow_eq_one.mp he1
  rw [pow_one] at this
  exact hne ((div_eq_one_iff_eq h0).mp this)

theorem Roster.node_order (hs : Roster m k s) (hz : z ∈ nodes s) : orderOf z ≤ m^14 := by
  obtain ⟨d,hd,hz'⟩ := (family_spectrum hs.room hs.bound hs.sub).roots ⟨z,hz⟩
  rw [← show d = orderOf z from hz'.eq_orderOf]
  exact (mem_Icc.mp hd).2

theorem Roster.node_count (hs : Roster m k s) : (nodes s).card ≤ m^14 := by
  simpa only [Fintype.card_coe] using (family_spectrum hs.room hs.bound hs.sub).size

theorem Roster.sieve_value (hs : Roster m k s) (hz : z ∈ nodes s) (hw : w ∈ nodes s)
    (L : ℕ) : eval (w^L/z^L) (sieve m) = if w^L = z^L then 1 else 0 := by
  have hx := pow_ne_zero L (unit_ne (node_unit hz))
  split_ifs with he
  · rw [he,div_self hx,sieve_at]
  · have hh := Nat.mul_le_mul (hs.node_order hz) (hs.node_order hw)
    rw [← pow_add] at hh
    apply sieve_off (Nat.mul_pos (node_root hz).2.1 (node_root hw).2.1) hh _
      (mt (div_eq_one_iff_eq hx).mp he)
    have hw' := (node_root hw).2.2.pow_eq_one_iff_dvd _ |>.mpr
      (dvd_mul_left (orderOf w) (orderOf z))
    have hz' := (node_root hz).2.2.pow_eq_one_iff_dvd _ |>.mpr
      (dvd_mul_right (orderOf z) (orderOf w))
    rw [div_pow,pow_right_comm w,pow_right_comm z,hw',hz',one_pow,div_one]

end
end Arithmetic
