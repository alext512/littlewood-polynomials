import Sw.LeanReadout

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

open Criteria

theorem AlignedSites.paired (j : AlignedSites n r S E u A w)
    (pair : WithReflection n r A w)
    (even : Even n) (pn : 2^5703028 ≤ n)
    (lo : 725000 ≤ r+1) (hi : r+1 ≤ 1028812880431) :
    ∃ y, Reached (joint n (r+1) 923521) (traceAt w n) (valuesOf A n) y ∧
        Prescribed n r (extendFin y) := by
  obtain ⟨m,rfl⟩ := even
  have g : ∀ i : Fin (m+m), w i.rev = ((-1:ℤ)^r:ℤ)*w i := by
    intro i
    rw [rev_val,Int.cast_pow,Int.cast_neg,Int.cast_one]
    exact (pair i i.isLt).2
  have f : ∀ i : Fin (m+m), A.coeff i.rev = (-1)^r*A.coeff i := by
    intro i
    rw [rev_val]
    exact (pair i i.isLt).1
  obtain ⟨y,e⟩ := (Wide.reflection j.interior (sign_cases r) lo hi pn j.equal j.odd g f).attained
  exact ⟨_,double_read (sign_cases r) g f e,doubled_signed (sign_cases r) y⟩

theorem seven (d : Design h l ρ z) (p : Requests (h*large) E u) :
    ∃ f, Signs (h*large) f ∧ Exact (h*large) (wide_order l ρ) f ∧
        Writes (h*large) f z ∧ Follows E u f := by
  obtain ⟨A,w,hits⟩ := paper_71 d p
  have len := large_binary.trans (positive_length d.positive).1
  have r := order_range d.pos d.last d.rem
  obtain ⟨y,a⟩ := (Wide.full (k:=wide_order l ρ+1) hits.interior (by omega) (by omega) len hits.equal hits.odd).attained
  obtain ⟨s,o,j,e⟩ := hits.solution p.signs a
  exact ⟨_,s,o,writes j,e⟩

theorem seven_signed (d : Design h l ρ z) (v : FaceLaw h ((-1)^wide_order l ρ) z)
    (p : Requests (h*large) E u) (c : Consistent (h*large) (wide_order l ρ) E u) :
    ∃ f, Signs (h*large) f ∧ Exact (h*large) (wide_order l ρ) f ∧
        Writes (h*large) f z ∧ Prescribed (h*large) (wide_order l ρ) f ∧
        Follows E u f := by
  obtain ⟨B,f,A,w,_,inc,sub,sg,_,hits,pair⟩ := paper_71_signed d v p c
  have len := large_binary.trans (positive_length d.positive).1
  have r := order_range d.pos d.last d.rem
  obtain ⟨y,a,b⟩ := hits.paired pair (even_large h) len (by omega) (by omega)
  obtain ⟨s,o,j,e⟩ := hits.solution sg a
  exact ⟨_,s,o,writes j,b,fun i hi => (e _ (inc hi)).trans (sub _ hi)⟩

end Refinement

end
end Shortest.Frequency
