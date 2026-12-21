import Arithmetic.QuotientData
import Arithmetic.ProgressionTest
import Arithmetic.ManuscriptOne

/-! The two conventions for quantifying over successful integer classes. -/
namespace Arithmetic
open Finset Filter Polynomial
noncomputable section

variable {m n k : ℕ} {a c : ℝ} {r : Bool}

abbrev IntegerClass (m k : ℕ) (a : ℝ) := AdjoinRoot (listPoly (retained m k a))

def Accepts (m n k : ℕ) (r : Bool) (a c : ℝ) (g : IntegerClass m k a) : Prop :=
  0 < k ∧ k ≤ cap m ∧
    QuotientTest n r (orderPoly m k) (s := retained m k a)
      (fun _ hd => (powers_primePow hd).pos) g c

theorem accepts_mk (hm : 2 ≤ m) (hn : InBlock m n) (G : ℤ[X]) :
    Accepts m n k r a c (AdjoinRoot.mk _ G) ↔ Success m n k r a c G := by
  rw [Accepts,Success]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro hk
  exact quotient_test_iff hn.pos r (order_monic_cap hm hk) _ _ _

theorem box_classes (hm : 2 ≤ m) (hn : InBlock m n) :
    Box m n k r a c ↔ ∃ g, Accepts m n k r a c g := by
  constructor
  · rintro ⟨G,hG⟩
    exact ⟨_,(accepts_mk hm hn G).mpr hG⟩
  · rintro ⟨g,hg⟩
    obtain ⟨G,rfl⟩ := AdjoinRoot.mk_surjective g
    exact ⟨_,(accepts_mk hm hn G).mp hg⟩

def ClassCount (m n k : ℕ) (r : Bool) (a : ℝ) (g : IntegerClass m k a) : Prop :=
  ∃ S : Finset (Bits n), Real.exp ((block m:ℝ)^eps m) < (S.card:ℝ) ∧
    ∀ f ∈ S, Obstruction.Exact n (signs f) k ∧
      wordPoly ℝ n (fun j => (signs f j : ℝ)) %ₘ
        (orderPoly m k * listPoly (retained m k a)).map toReal = realData (orderPoly m k) g ∧
      (r = true → Mirror n k (signs f)) ∧
      (r = false → ∀ σ : ℤ, σ = 1 ∨ σ = -1 → ¬ Reflection n σ (signs f))

theorem quotient_one :
    ∀ᶠ m : ℕ in atTop, ∀ n k r, InBlock m n → 0 < k → ∀ a, Allowed m a →
      (AtLeast n k r → ∃ g, Accepts m n k r a 1 g) ∧
      ((∃ g, Accepts m n k r a (1-margin m a) g) → Exact n k r) ∧
      (∀ g, Accepts m n k r a (1-margin m a) g → ClassCount m n k r a g) := by
  classical
  filter_upwards [eventually_ge_atTop 2, Grid.manuscript_one, Grid.strict_uniform] with m hm h hc
  intro n k r hn hk a ha
  obtain ⟨ho,hi,_⟩ := h n k r hn hk a ha
  refine ⟨fun he => (box_classes hm hn).mp (ho he),
    fun he => hi ((box_classes hm hn).mpr he),?_⟩
  intro g hg
  obtain ⟨G,rfl⟩ := AdjoinRoot.mk_surjective g
  have he := (accepts_mk hm hn G).mp hg
  have hp := order_monic_cap hm he.2.1
  refine ⟨witnesses m n k r a G,hc n k r hn hk a ha G he,?_⟩
  intro f hf
  have hw := (mem_filter.mp hf).2
  rw [realData_mk hp (list_monic _)]
  exact ⟨hw.1,(Realizes.remainder_iff hp (list_monic _)).mp hw.realizes,
    hw.2.1.mpr,by rintro rfl; exact Witness.no_reflection hn.pos hw⟩

end
end Arithmetic
