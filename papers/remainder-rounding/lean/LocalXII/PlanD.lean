import LocalXII.Readback

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Schedule
open SignReserve Compression
variable {n d D q w : ℕ} {m g : ℕ → ℕ} {mode : Option ℤ} {L G T : ℤ[X]}
  {A δ : ℝ} {H : ℕ → ℤ} {W : ℕ → ℝ} {x : Data} {oracle : ℕ → Vec G}

def Plan (m : ℕ → ℕ) (n D : ℕ) (mode : Option ℤ) (G T : ℤ[X]) (full : Vec G) (x : Data) :=
  Issued (joint m G D) G mode m (LocalXII.spectrum G) n D (T %ₘ joint m G D) (toWord G full) x

theorem input_eq (m g : ℕ → ℕ) (D : ℕ) (P : ℤ[X]) :
    P %ₘ layers D m %ₘ layers D (shared m g) = P %ₘ layers D (shared m g) :=
  modByMonic_eq_of_dvd_sub (layers_monic _ _)
    ((common_layers D m g).input.trans (Input.residue (layers_monic _ _) _))

theorem plan_exists (h : Signed L d) (hd : d ≤ D) (n0 : 0 < n)
    (sl : Slack (layers D m) n H W mode δ) (G : ℤ[X]) (u : Vec G) :
    ∃ x, Plan m n D mode G (pack n H %ₘ layers D m) u x := by
  unfold Plan joint
  rw [input_eq]
  exact issue_exists n0 (sl.frame n0) (layers_monic D _) (layer_rc (h.pos.trans_le hd) _)
    G m _ D _

theorem apply_plan (h : Signed L d) (c : GcdOf L d G) (dd : d ≤ D) (nn : 0 < n)
    (long : 100*D^7 ≤ n) (p : Offer m (LocalXII.spectrum G) D n A)
    (sl : Slack (layers D m) n H W mode δ)
    (issued : Plan m n D mode G (pack n H %ₘ layers D m) (pref G W n) x) :
    Built m (LocalXII.spectrum G) n D mode (pack n H) (pack n W) A x := by
  have gt := spectrum_eq h c dd
  have rank : (layers D (LocalXII.spectrum G)).natDegree ≤ D := by
    rw [gt]; exact (c.rank h).2.trans dd
  have ok : Agree (joint m G D) (pack n H) (pack n W) :=
    (Polynomial.map_dvd toReal (common_layers D m _).input).trans sl.align
  refine issued_correct (h.pos.trans_le dd) long rank p (sl.frame nn) ok ?_
  unfold Plan joint at issued
  rw [input_eq,full h c] at issued
  rwa [gt]

theorem local_explicit (h : Signed L d) (c : GcdOf L d G) (dd : d ≤ D)
    (long : 100*D^7 ≤ n) (gap₀ : 48*(D:ℝ)^9*A ≤ n*δ)
    (s : Sizes d q w δ) (enough : 4*w ≤ n)
    (p : Offer m (LocalXII.spectrum G) D n A) (sl : Slack (layers D m) n H W mode δ)
    (eq : ∀ b ≤ n, oracle b = pref G W b)
    (issued : Plan m n D mode G (pack n H %ₘ layers D m) (oracle n) x) :
    Reduced n D x ∧ Realized m G D n H W mode (reply L G d w n D mode x oracle)
      (errorBound G w + 4*(D:ℝ)^9*A) := by
  have pos := s.posWidth
  have nn : 0 < n := by omega
  have hd : 1 ≤ D := h.pos.trans_le dd
  rw [eq n le_rfl] at issued
  have built := apply_plan h c dd nn long p sl issued
  refine ⟨built.toReduced,?_⟩
  have gt := spectrum_eq h c dd
  have hc : Common (layers D m) G (joint m G D) := by
    have a := common_layers D m (LocalXII.spectrum G)
    rw [gt] at a
    exact a
  let T := Data.integer n D mode x
  let V := Data.real n D mode x (pack n W)
  have frame := built.frame
  have ag := built.agree
  rw [gt] at ag
  have room := built.budget.slack nn gap₀ (fun i hi => by rw [pack_coeff _ hi]; exact sl.cap i hi)
  have a : Rounded G n T.coeff V.coeff (reply L G d w n D mode x oracle) (errorBound G w) ∧
      WordSpec n (reply L G d w n D mode x oracle) mode := by
    rw [reply_word h c built.toReduced long mode w (pack n W) (fun b hb => (eq b hb).trans
      (on_range G W hb))]
    exact blocks_correct h c s enough frame.odd (ag.prefix h c frame.fitZ frame.fitR) room frame.pair
  have z := a.1.intact
  rw [pack_back frame.fitZ] at z
  have mass : ∑ i ∈ range n, |V.coeff i-W i| ≤ 4*(D:ℝ)^9*A := by
    refine le_trans (le_of_eq ?_) built.budget.mass
    exact sum_congr rfl fun i hi => by rw [coeff_sub,pack_coeff _ (mem_range.mp hi)]
  refine ⟨a.1.bits,a.2,hc,?_,exact_at_target hd c hc built.protect built.keep z,
    a.1.discrepancy.change mass⟩
  rw [← sub_add_sub_cancel _ T _]
  exact dvd_add (hc.output.trans z) built.keep

end Schedule

end
end LocalXII
