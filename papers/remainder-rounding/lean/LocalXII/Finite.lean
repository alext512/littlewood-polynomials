import LocalXII.Realized

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

open SignReserve
variable {L G : ℤ[X]} {n d D q w : ℕ} {m : ℕ → ℕ} {A δ : ℝ} {mode : Option ℤ}
    {H : ℕ → ℤ} {W : ℕ → ℝ}

/-- Part D with its exact finite guards. The word is shared by every row
and interval. The only required price comparisons are at deficient orders. -/
theorem round_explicit (h : Signed L d) (c : GcdOf L d G) (dd : d ≤ D)
    (long : 100*D^7 ≤ n) (gap : 48*(D:ℝ)^9*A ≤ n*δ)
    (s : Sizes d q w δ) (enough : 4*w ≤ n)
    (p : Offer m (spectrum G) D n A) (slack : Slack (layers D m) n H W mode δ) :
    ∃ f, Realized m G D n H W mode f (errorBound G w + 4*(D:ℝ)^9*A) := by
  have pos := s.posWidth
  have nn : 0 < n := by omega
  have hd : 1 ≤ D := h.pos.trans_le dd
  have gt := spectrum_eq h c dd
  have rank : (layers D (spectrum G)).natDegree ≤ D := by
    rw [gt]; exact (c.rank h).2.trans dd
  have hc : Common (layers D m) G (joint m G D) := by
    have a := common_layers D m (spectrum G)
    rw [gt] at a
    exact a
  have ok : Agree (joint m G D) (pack n H) (pack n W) :=
    (Polynomial.map_dvd toReal hc.input).trans slack.align
  obtain ⟨T,V,frame,keep,agree,protect,budget⟩ :=
    LocalXII.extend hd rank long p (slack.frame nn) ok
  rw [gt] at agree
  have room := budget.slack nn gap (fun i hi => by rw [pack_coeff _ hi]; exact slack.cap i hi)
  let f := blocks L G d w n (pref G (castZ T.coeff) (n/2)) (pref G V.coeff) mode
  have a : Rounded G n T.coeff V.coeff f (errorBound G w) ∧ WordSpec n f mode :=
    blocks_correct h c s enough frame.odd (agree.prefix h c frame.fitZ frame.fitR) room frame.pair
  have z := a.1.intact
  rw [pack_back frame.fitZ] at z
  have mass : ∑ i ∈ range n, |V.coeff i-W i| ≤ 4*(D:ℝ)^9*A := by
    refine le_trans (le_of_eq ?_) budget.mass
    exact sum_congr rfl fun i hi => by rw [coeff_sub,pack_coeff _ (mem_range.mp hi)]
  refine ⟨f,a.1.bits,a.2,hc,?_,exact_at_target hd c hc protect keep z,
    a.1.discrepancy.change mass⟩
  rw [← sub_add_sub_cancel _ T _]
  exact dvd_add (hc.output.trans z) keep

end
end LocalXII
