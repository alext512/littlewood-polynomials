import Arithmetic.Dyadic
import Arithmetic.Cap

/-! Downstream consequences of a classwise count, with the hypotheses exposed.
They use reflection at the requested order only. -/
namespace Arithmetic
open Finset Filter Polynomial
open scoped Classical
noncomputable section

variable {m n k : ℕ} {a : ℝ} {r : Bool} {G : ℤ[X]}

def Many (m n k : ℕ) (r : Bool) (a : ℝ) (G : ℤ[X]) : Prop :=
  Real.exp ((block m : ℝ) ^ eps m) ≤ ((witnesses m n k r a G).card : ℝ)

def CountsAt (m : ℕ) : Prop :=
  ∀ n k r, InBlock m n → 0 < k → ∀ a : ℝ, Allowed m a →
    ∀ G, Success m n k r a (1-margin m a) G → Many m n k r a G

theorem Many.witness (h : Many m n k r a G) :
    ∃ f : Bits n, Witness n k r (orderPoly m k) (listPoly (retained m k a)) G f := by
  have hc : 0 < ((witnesses m n k r a G).card : ℝ) := (Real.exp_pos _).trans_le h
  obtain ⟨f,hf⟩ := card_pos.mp (by exact_mod_cast hc : 0 < (witnesses m n k r a G).card)
  exact ⟨f, (mem_filter.mp hf).2⟩

theorem Many.exact (h : Many m n k r a G) : Exact n k r := by
  obtain ⟨f,hf,hr,_⟩ := h.witness
  exact ⟨f,hf,hr.mpr⟩

theorem CountsAt.sufficient (h : CountsAt m) (hn : InBlock m n) (ha : Allowed m a)
    (hi : Box m n k r a (1-margin m a)) : Exact n k r := by
  obtain ⟨G,hG⟩ := hi
  exact (h n k r hn hG.1 a ha G hG).exact

def Decides (m n : ℕ) : Prop :=
  ∀ k : ℕ, 0 < k → ∀ r : Bool,
    (AtLeast n k r ↔ Outer m n k r) ∧ (Outer m n k r ↔ Inner m n k r) ∧
    (Inner m n k r ↔ Exact n k r)

theorem decisions (h : ∀ᶠ m : ℕ in atTop, CountsAt m) :
    ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, InBlock m n → n ∉ exceptions m → Decides m n := by
  filter_upwards [h,full_necessity,eventually_ge_atTop 2] with m hc ho hm
  intro n hn he k hk r
  have h1 := ho n k r hn hk
  have h2 : Outer m n k r → Inner m n k r := fun hw => by
    by_contra hb
    exact he (mem_exceptions.mpr ⟨hn,k,hk,r,hw,hb⟩)
  have h3 : Inner m n k r → Exact n k r := hc.sufficient hn (allowed_eps hm)
  exact ⟨⟨h1, fun h => exact_atLeast (h3 (h2 h))⟩, ⟨h2,inner_outer⟩,
    ⟨h3, fun h => h2 (h1 (exact_atLeast h))⟩⟩

theorem Decides.atLeast_exact (h : Decides m n) (hk : 0 < k) :
    AtLeast n k r ↔ Exact n k r :=
  (h k hk r).1.trans ((h k hk r).2.1.trans (h k hk r).2.2)

theorem Decides.no_hole (h : Decides m n) : ¬ hole n := by
  rintro ⟨t,k,hk,hl,ht,hb⟩
  exact hb ((h.atLeast_exact hk).mp (ht.free_weaken hl))

theorem Decides.free_spectrum (h : Decides m n) {t : ℕ}
    (ht : IsGreatest {i : ℕ | AtLeast n i false} t) :
    {i : ℕ | 0 < i ∧ Exact n i false} = Set.Icc 1 t := by
  ext i
  constructor
  · exact fun ⟨hi,hj⟩ => ⟨hi,ht.2 (exact_atLeast hj)⟩
  · rintro ⟨hi,hj⟩
    exact ⟨hi,(h.atLeast_exact hi).mp (AtLeast.free_weaken ht.1 hj)⟩

theorem max_order_exists (hn : 0 < n) :
    ∃ t, IsGreatest {i : ℕ | AtLeast n i false} t := by
  let S := (range n).filter fun i => AtLeast n i false
  have hz : AtLeast n 0 false :=
    ⟨fun _ => false,fun i hi => by omega,fun he => Bool.noConfusion he⟩
  have hs : S.Nonempty := ⟨0,mem_filter.mpr ⟨mem_range.mpr hn,hz⟩⟩
  refine ⟨S.max' hs, (mem_filter.mp (max'_mem S hs)).2, ?_⟩
  intro i hi
  exact le_max' S i (mem_filter.mpr ⟨mem_range.mpr (AtLeast.lt_length hn hi),hi⟩)

def failure (n : ℕ) : Prop := 0 < n ∧ ¬ Decides (ell n) n

theorem ByBlock.of_subset {D E : ℕ → Finset ℕ} (h : ByBlock E a)
    (hs : ∀ᶠ m : ℕ in atTop, D m ⊆ E m) : ByBlock D a := by
  intro η hη
  filter_upwards [hs,h η hη] with m hs hm
  exact (Nat.cast_le.mpr (card_le_card hs)).trans hm

theorem failed_le (h : ∀ᶠ m : ℕ in atTop, CountsAt m)
    (he : ByBlock exceptions a) : ByBlock (slice failure) a := by
  apply he.of_subset
  filter_upwards [decisions h] with m hm
  intro n hn
  obtain ⟨hb,_,hf⟩ := mem_slice.mp hn
  rw [hb.log_eq] at hf
  by_contra h'
  exact hf (hm n hb h')

theorem holes_le (h : ∀ᶠ m : ℕ in atTop, CountsAt m)
    (he : ByBlock exceptions a) (ha : 0 ≤ a) : UpTo holesThrough a := by
  have hp := (failed_le h he).sumThrough ha
  intro η hη
  filter_upwards [hp η hη] with Y hY
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) hY
  intro n hn
  obtain ⟨hi,hh⟩ := mem_filter.mp hn
  obtain ⟨hn,hy⟩ := mem_Icc.mp hi
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ.mpr hy),hn,fun hd => hd.no_hole hh⟩

end
end Arithmetic
