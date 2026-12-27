import LocalXII.CombineBus
import LocalXII.Precision

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Cost
open SignReserve Schedule Compression
open scoped Classical
variable {n d s j D u v q b : ℕ} {m g : ℕ → ℕ} {mode : Option ℤ}
  {L P G T : ℤ[X]} {A B W : ℝ[X]} {x y : ℝ}

open Circuit
variable {f : ℕ → ℝ} {a r : ℕ}

theorem timed_precision (c : Circle D P) (hs : 0 < s) (scale : ∀ i < s, Whole q (f i))
    (size : ∀ i < s, |f i| ≤ 2^b) (r : ℕ) (cut : a ≤ n) :
    Precise c.monic q (b+mapBits D n) (rep P (timed s f r a)) := by
  refine precision c ?_ ?_ ((word_degree _ _).trans (by omega))
  · intro i
    rw [timed,Compression.site]
    split
    · exact scale _ (Nat.mod_lt _ hs)
    · exact whole_zero _
  · intro i
    rw [timed,Compression.site]
    split
    · exact size _ (Nat.mod_lt _ hs)
    · rw [abs_zero]; positivity

theorem tower_precision {ι : Type} {pt : ι} {wire : Fin s → ι} {x : ι → Residue P}
    (c : Circle D P) (hs : 0 < s) (h : Loaded s pt wire x (rep P) f)
    (scale : ∀ i < s, Whole q (f i)) (size : ∀ i < s, |f i| ≤ 2^b)
    {e : ℕ} (depth : a < 2^e) (cut : a ≤ n) (i : Bus s) :
    Precise c.monic q (b+mapBits D n) (tower hs pt wire e a x i) := by
  obtain ⟨p,h'⟩ := tower_represents hs h depth
  cases i with
  | none =>
    rw [p]
    exact (monomial_precision c _ cut).raise (Nat.le_add_left _ _)
  | some l =>
    rw [h' l]
    exact timed_precision c hs scale size l.val cut

theorem weight_precision (c : Circle D P) (hs : s ∈ Icc 1 D) (count : ∑ t ∈ Icc 1 D, g t ≤ D)
    (hj : j ≤ D) (hn : 2 ≤ n) (i t : ℕ) :
    Precise c.monic (boxDiv s D g*(n/2)) (D+mapBits D 0)
      (rep P (C (Compression.weight s D j g i t / ((n/2:ℕ):ℝ)))) := by
  obtain ⟨h,u⟩ := scaled_weight hs count hj hn i t
  exact scalar_precision c u h

def itemBits (b D n : ℕ) :=
  D+mapBits D 0 + mapBits D n + Spec.digits D + mapBits D (D+D) +
     (b+mapBits D n) + Spec.digits D + mapBits D (D+D)

theorem part_precision (c : Circle D P) (hs : s ∈ Icc 1 D) (count : ∑ t ∈ Icc 1 D, g t ≤ D)
    (hj : j ≤ D) (hn : 2 ≤ n) (scale : ∀ i < s, Whole q (f i))
    (size : ∀ i < s, |f i| ≤ 2^b) (u : ℕ) (start : a ≤ n) (i t : ℕ) :
    Precise c.monic (q*(boxDiv s D g*(n/2))) (itemBits b D n)
      (rep P (part s u f a (n/2) (Compression.weight s D j g i t))) := by
  have p := Precise.times c (weight_precision c hs count hj hn i t)
    (monomial_precision (q:=1) c a start)
  have tail : min (n/2) (u-a) ≤ n := (min_le_left _ _).trans (Nat.div_le_self _ _)
  have done := Precise.times c p (timed_precision c (mem_Icc.mp hs).1 scale size (a%s) tail)
  rw [mul_one,mul_comm _ q,← _root_.map_mul,← _root_.map_mul] at done
  exact done

end Cost

end
end LocalXII
