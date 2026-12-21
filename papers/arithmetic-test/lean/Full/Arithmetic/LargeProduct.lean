import Arithmetic.Forced

/-! Literal products over every large prime. There is no implicit
restriction to a retained list in the statement of (43). -/
namespace Arithmetic
open Filter Finset
open scoped Topology Classical
noncomputable section

def selected (m k : ℕ) (a : ℝ) (strict : Bool) (p : ℕ) :=
  p.Prime ∧ Large m p ∧ (if strict then a < ratio m k p else a ≤ ratio m k p)

def largeProduct (m k : ℕ) (a : ℝ) (strict : Bool) :=
  ∏ᶠ p : ℕ, if selected m k a strict p then p else 1

variable {m k p : ℕ} {a x : ℝ} {M K : ℕ → ℕ} {A : ℕ → ℝ} {strict : Bool}

theorem selected_iff (hm : Broad m) (hk : k ≤ cap m) (ha : eps m ≤ a) :
    selected m k a strict p ↔ p ∈ (if strict then over m k a else above m k a) := by
  have he := hm.room.1
  have h1 (hp : p ∈ full m k) (hl : Large m p.minFac) : p.Prime ∧ Large m p := by
    have hh := hm.large_prime hk hp hl
    exact ⟨hh,by rwa [hh.minFac_eq] at hl⟩
  have h2 (hp : p.Prime) (hl : Large m p) (h : a ≤ ratio m k p) :
      p ∈ full m k ∧ Large m p.minFac :=
    ⟨(mem_full (by omega : 2 ≤ m)).mpr ⟨hp.isPrimePow,ha.trans h⟩,by rwa [hp.minFac_eq]⟩
  cases strict
  · simp only [selected,Bool.false_eq_true,if_false,mem_above]
    exact ⟨fun ⟨hp,hl,h⟩ => ⟨(h2 hp hl h).1,(h2 hp hl h).2,h⟩,
      fun ⟨hp,hl,h⟩ => ⟨(h1 hp hl).1,(h1 hp hl).2,h⟩⟩
  · simp only [selected,if_true,mem_over]
    exact ⟨fun ⟨hp,hl,h⟩ => ⟨(h2 hp hl h.le).1,(h2 hp hl h.le).2,h⟩,
      fun ⟨hp,hl,h⟩ => ⟨(h1 hp hl).1,(h1 hp hl).2,h⟩⟩

theorem large_product_eq (hm : Broad m) (hk : k ≤ cap m) (ha : eps m ≤ a) (strict : Bool) :
    largeProduct m k a strict = primeProduct (if strict then over m k a else above m k a) := by
  let f := fun p => if selected m k a strict p then p else 1
  let t := if strict then over m k a else above m k a
  have h (p) : selected m k a strict p ↔ p ∈ t := selected_iff hm hk ha
  have he : Function.mulSupport f ⊆ (t : Set ℕ) := by
    intro p hp
    change f p ≠ 1 at hp
    exact (h p).mp (by by_contra hn; exact hp (if_neg hn))
  exact (finprod_eq_prod_of_mulSupport_subset f he).trans
    (prod_congr rfl fun p hp => if_pos ((h p).mpr hp))

theorem Regime.forty_three (h : Regime M K x) (ha : Tendsto A atTop (𝓝 a)) (ha0 : 0 < a)
    (strict : Bool) :
    (∀ᶠ i in atTop, {p : ℕ | selected (M i) (K i) (A i) strict p}.Finite) ∧
    Tendsto (fun i => Real.log (largeProduct (M i) (K i) (A i) strict:ℝ) / scale (M i))
      atTop (𝓝 (x/a)) := by
  let S := fun i => if strict then over (M i) (K i) (A i) else above (M i) (K i) (A i)
  have he := (eps_zero.comp h.blocks).eventually_lt ha ha0
  have hf : ∀ᶠ i in atTop, ∀ p : ℕ, selected (M i) (K i) (A i) strict p ↔ p ∈ S i := by
    filter_upwards [h.large,h.orders,he] with i hm hk hle p
    exact selected_iff hm hk.2 hle.le
  constructor
  · filter_upwards [hf] with i hi
    exact (S i).finite_toSet.subset fun p hp => (hi p).mp hp
  have hp : ∀ᶠ i in atTop, ∀ p ∈ S i, Nat.Prime p := by
    filter_upwards [hf] with i hi p hp
    exact ((hi p).mpr hp).1
  have hs : ∀ᶠ i in atTop, over (M i) (K i) (A i) ⊆ S i ∧ S i ⊆ above (M i) (K i) (A i) := by
    apply Eventually.of_forall
    intro i
    unfold S
    split <;> simp [over_above]
  apply (product_limit hp (h.mass_limit ha ha0 hs)).congr'
  filter_upwards [h.large,h.orders,he] with i hm hk hle
  rw [large_product_eq hm hk.2 hle.le strict]

end
end Arithmetic
