import LocalXII.SiteBill

namespace LocalXII
open Polynomial Finset SignReserve
noncomputable section

namespace Backend
open Schedule
variable {d n b w i a j t q : ℕ} {L G : ℤ[X]} {H : ℕ → ℤ} {W : ℕ → ℝ}
  {δ : ℝ} {mode : Option ℤ} {Q : Query} {F : DetZ} {x y z : Vec G}
variable {D k : ℕ} {m : ℕ → ℕ} {A : ℝ} {a : Data} {oracle : ℕ → Vec G}
def Usage (L G : ℤ[X]) (d w n D : ℕ) (mode : Option ℤ) (a : Data)
    (oracle : ℕ → Vec G) : Prop :=
  ∀ (Q : Query) (F : DetZ), ExactQuery Q → ExactDet F → ∀ i < n,
    let t := tip G n (a.early + first D a.logs)
    let cut := fun j => update G mode a n D (ask w n i mode j) (oracle (ask w n i mode j))
    call Q F L G d w n i mode t (cut 0) (cut 1) = reply L G d w n D mode a oracle i ∧
    Charged Q F L G d w n i mode t (cut 0) (cut 1)

theorem used (h : Signed L d) (c : GcdOf L d G) (dd : d ≤ D)
    (long : 100*D^7 ≤ n) (gap₀ : 48*(D:ℝ)^9*A ≤ n*δ)
    (s : Sizes d q w δ) (enough : 4*w ≤ n)
    (p : Offer m (LocalXII.spectrum G) D n A) (sl : Slack (Arithmetic.layers D m) n H W mode δ)
    (eq : ∀ b ≤ n, oracle b = pref G W b)
    (issued : Plan m n D mode G (pack n H %ₘ Arithmetic.layers D m) (oracle n) a) :
    Usage L G d w n D mode a oracle := by
  have pos := s.posWidth
  have nn : 0 < n := by omega
  rw [eq n le_rfl] at issued
  have built := apply_plan h c dd nn long p sl issued
  have ag := built.agree
  rw [spectrum_eq h c dd] at ag
  have room := built.budget.slack nn gap₀ (fun i hi => by rw [pack_coeff _ hi]; exact sl.cap i hi)
  intro Q F cq cf i hi
  refine ⟨call_eq cq cf _ _ _,?_⟩
  have fit (j) : ask w n i mode j ≤ n := (cut_le _ _ _).trans (Input.extent_le _ _)
  have read (j) := (eq _ (fit j)).trans (on_range G W (fit j))
  dsimp only
  rw [read 0,read 1,tip_value c.monic mode built.fits,readback h c built.toReduced long (fit 0),
    readback h c built.toReduced long (fit 1)]
  exact charged cq cf h c s enough built.frame.odd
    (ag.prefix h c built.frame.fitZ built.frame.fitR) built.frame.pair room hi

end Backend

end
end LocalXII
