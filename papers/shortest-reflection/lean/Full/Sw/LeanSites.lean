import Sw.LeanEquivalent
import Sw.WideTheorem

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

structure AlignedSites (n r : ℕ) (S : ℤ[X]) (E : Finset ℕ) (u : Word)
    (A : ℤ[X]) (w : Seq ℝ) : Prop where
  odd : Parity n A
  len : A.natDegree < n
  zeros : (X-1)^r ∣ A
  sharp : ¬ (X-1)^(r+1) ∣ A
  classes : X^923521-1 ∣ S-A
  interior : Wide.Interior n w E
  sites : ∀ i ∈ E, w i = u i
  equal : Aligned frame31 (r+1) n w A
  tests : Tests frame31 (r+1) n w A

def WithReflection (n r : ℕ) (A : ℤ[X]) (w : Seq ℝ) :=
  ∀ i < n, A.coeff (turn n i) = (-1)^r*A.coeff i ∧ w (turn n i) = (-1:ℝ)^r*w i

theorem on_sites {v : Seq ℝ} (t : Ready frame31 r n S A w)
    (le : E ⊆ range n) (few : 2^299*E.card ≤ n)
    (p : ∀ i ∈ E, u i=1 ∨ u i= -1) (a : Aligned frame31 (r+1) n v A)
    (b : ∀ i < n, i ∉ E → |v i| ≤ 999/1000) (e : ∀ i ∈ E, v i=u i) :
    AlignedSites n r S E u A v := by
  refine ⟨t.odd,t.len,t.zeros,t.sharp,t.cycle,⟨?_,b,le,few⟩,e,a,test_zero a⟩
  intro i hi
  by_cases k : i ∈ E
  · rw [e i k,real_sign p k]
  exact (b i hi k).trans (by norm_num)

theorem paper_71 (d : Design h l ρ z) (p : Requests (h*large) E u) :
    ∃ B w, AlignedSites (h*large) (wide_order l ρ) (plan31 z) E u B w := by
  obtain ⟨β,e,t⟩ := d.budget
  have g := (positive_length d.positive).1
  obtain ⟨a⟩ := (standard (invoice g e t (price_product h))).matching d.price d.usable
  have r := order_range d.pos d.last d.rem
  obtain ⟨B,w,j,_,v⟩ := precise31 a d.usable g r.1 r.2
  have f : 2^299*E.card ≤ h*large := by have := p.few; omega
  obtain ⟨y,q,b,e,_⟩ := moved j v (enough d.positive) d.support p.within f p.signs
  exact ⟨B,y,on_sites j p.within f p.signs q (fun i _ => b i) e⟩

end Refinement

end
end Shortest.Frequency
