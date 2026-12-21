import Sw.BigReflect
import Sw.BigTop

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Refinement
open Sieve
set_option exponentiation.threshold 6000000

variable {v : Tag} {p i j d k n r a b c m t β W M D R : ℕ} {s : Frame}
variable {F A S Z : ℤ[X]} {w : Symmetry.Seq ℝ}

open Symmetry Grid31 Reflection
variable {E : Finset ℕ} {u z : Word} {h l ρ : ℕ}

theorem charged_whole (d : Design h l ρ z) (p : Requests (h*large) E u) :
    ∃ f, Signs (h*large) f ∧ Exact (h*large) (wide_order l ρ) f ∧
        Writes (h*large) f z ∧ Follows E u f ∧ Tiny (h*large) (wide_order l ρ) f := by
  obtain ⟨A,w,hits,c⟩ := whole_bounded d p
  have len := large_binary.trans (positive_length d.positive).1
  have r := order_range d.pos d.last d.rem
  obtain ⟨y,a⟩ := (Wide.full (k:=wide_order l ρ+1) hits.interior (by omega) (by omega) len hits.equal hits.odd).attained
  obtain ⟨s,o,j,e⟩ := hits.solution p.signs a
  exact ⟨_,s,o,writes j,e,hits.top c a r.1 r.2 len⟩

theorem charged_signed (d : Design h l ρ z) (v : FaceLaw h ((-1)^wide_order l ρ) z)
    (p : Requests (h*large) E u) (c : Consistent (h*large) (wide_order l ρ) E u) :
    ∃ f, Signs (h*large) f ∧ Exact (h*large) (wide_order l ρ) f ∧
        Writes (h*large) f z ∧ Prescribed (h*large) (wide_order l ρ) f ∧
        Follows E u f ∧ Tiny (h*large) (wide_order l ρ) f := by
  obtain ⟨B,f,A,w,_,inc,sub,sg,_,hits,pair,m⟩ := signed_bounded d v p c
  have len := large_binary.trans (positive_length d.positive).1
  have r := order_range d.pos d.last d.rem
  obtain ⟨y,a,b⟩ := hits.paired pair (even_large h) len (by omega) (by omega)
  obtain ⟨s,o,j,e⟩ := hits.solution sg a
  exact ⟨_,s,o,writes j,b,(fun i hi => (e _ (inc hi)).trans (sub _ hi)),hits.top m a r.1 r.2 len⟩

end Refinement

end
end Shortest.Frequency
