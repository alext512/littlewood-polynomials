import Arithmetic.ErrorReflection

/-! Simultaneous version of (28), with the target means fixed throughout
and with all previously specified congruences and symmetry intact. -/
namespace Arithmetic
open Finset Filter Polynomial
noncomputable section

variable {m n k d : ℕ} {a c η : ℝ} {D H J G : ℤ[X]} {W : ℝ[X]} {r : Bool}

def NearMeans (m n k : ℕ) (a t : ℝ) (H : ℤ[X]) (w : ℕ → ℝ) : Prop :=
  ∀ d ∈ extra m k \ retained m k a, ∀ z, IsPrimitiveRoot z d →
    ‖eval z ((H.map toReal - wordPoly ℝ n w).map rC)‖ ≤ Real.exp (score k d + t)

theorem lift_round (hm : Space m) (hn : InBlock m n) (hk : k ≤ cap m) (ha : Allowed m a)
    (hH : Lift n k r (orderPoly m k) (listPoly (retained m k a)) G H)
    {w : ℕ → ℝ} (hw : r = true → Reflects n k w) :
    ∃ D, Lift n k r (orderPoly m k) (listPoly (retained m k a)) G D ∧
      2 * pad m k (retained m k a) ∣ D-H ∧ NearMeans m n k a (Grid.loss m) D w := by
  obtain ⟨J,hJ,hdiv,he⟩ := rounding_before_average hm hn hk ha hH.1 (wordPoly ℝ n w)
  by_cases hr : r = true
  · have hp := pad_reverse hm.room hk (retained_sub_extra hm.ge ha.1)
    obtain ⟨D,hD,ha'⟩ := average_four hp hH.1 hJ (hH.2.2.2 hr) hdiv
    refine ⟨D,hH.adjust (average_le hJ hD) ha' (fun _ => average_fixed hD),ha',?_⟩
    intro d hd
    exact error_average hJ (word_degree n w) hD (word_reflects (hw hr)) (he d hd)
      (powers_primePow (mem_sdiff.mp hd).1).pos
  · have ht : 2 * pad m k (retained m k a) ∣ J-H :=
      (mul_dvd_mul_right (⟨2,by norm_num⟩ : (2:ℤ[X]) ∣ 4) _).trans hdiv
    exact ⟨J,hH.adjust hJ ht (fun h => (hr h).elim),ht,he⟩

theorem twenty_eight (hη : 0 < η) :
    ∀ᶠ m : ℕ in atTop, ∀ n k r a c G, InBlock m n → Allowed m a →
      Success m n k r a c G →
      ∃ (B A H : ℤ[X]) (w : ℕ → ℝ),
        Initial n k r (orderPoly m k) (listPoly (retained m k a)) G B A ∧
        (∀ j < n, |w j| ≤ c) ∧ (r = true → Reflects n k w) ∧
        Realizes n (orderPoly m k) (listPoly (retained m k a)) G w ∧
        Lift n k r (orderPoly m k) (listPoly (retained m k a)) G H ∧
        2 * pad m k (retained m k a) ∣ H - orderPoly m k * (B+2*A) ∧
        NearMeans m n k a (η * width m) H w := by
  filter_upwards [space_eventually,Grid.loss_small hη] with m hm hl
  intro n k r a c G hn ha h
  obtain ⟨B,A,w,hI,hw,hr,hg⟩ := h.means hm.room hn ha
  obtain ⟨H,hH,hd,he⟩ := lift_round hm hn h.2.1 ha hI.lift hr
  refine ⟨B,A,H,w,hI,hw,hr,hg,hH,hd,?_⟩
  intro d h z hz
  exact (he d h z hz).trans (Real.exp_le_exp.mpr (add_le_add_left hl _))

end
end Arithmetic
