import Reflection.Freedom
import Reflection.LowReverse
import Reflection.Projection

namespace Reflection

variable {l n : ℕ} {c : ℤ} {X U : Family} {f : ℕ → ℤ} {P : (ℕ → ℤ) → Prop}

/-- Coordinate version for any raw triple sums. -/
theorem coordinate_peak {R : ℕ → ℤ} (hl : Odd l) (hc : 0 < c)
    (rep : Represents l c R X) (rev : Invariant l X)
    (reg : ∀ i < l, Regular (X i)) (dir : ∀ i < l, Direction (U i)) :
    ∃ k T, Three k ∧ Supported l T ∧ Corrected l (update l X (change U k T)) ∧
      ∀ S, Acts l c R (change U k T) S → Peak l c S := by
  obtain ⟨k,T,hk,supp,done⟩ := correction hl rev reg dir
  exact ⟨k,T,hk,supp,done,fun _ step => projection hc.le (rep.after step) done.2.2⟩

/-- All conclusions use the same integer change g. No representation of a
freely selected corrected target is assumed. The available directions are
at degree two before reversal, with both lower projections vanishing. -/
theorem quadratic (hl : Odd l) (hn : 3*l ∣ n) (hc : 0 < c)
    (sig : Signed n (-1) f) (zero : Lower n l f)
    (rep : Represents l c (jet n l f 2) X)
    (reg : ∀ i < l, Regular (X i)) (dir : ∀ i < l, Direction (U i))
    (free : Freedom P n l c U) :
    ∃ k T g, Three k ∧ Supported l T ∧ P g ∧ Lower n l g ∧
      Represents l c (jet n l g 2) (change U k T) ∧
      Corrected l (update l X (change U k T)) ∧
      Represents l c (jet n l (adjust n f g) 2) (update l X (change U k T)) ∧
      Signed n (-1) (adjust n f g) ∧ Lower n l (adjust n f g) ∧
      Peak l c (jet n l (adjust n f g) 2) := by
  have inv := primitive_fixed hn zero sig hc rep
  obtain ⟨k,T,hk,supp,done,all⟩ := coordinate_peak hl hc rep inv reg dir
  obtain ⟨g,pg,zg,rg⟩ := free.realize hk T
  have step := actual_change hn zg rg f
  exact ⟨k,T,g,hk,supp,pg,zg,rg,done,rep.after step,actual_symmetry sig g,
    (zero.add zg).add (zg.reversed hn),all _ step⟩

/-- Expanded sup norm statement for the physical projection in (38). -/
theorem eq35 (hl : Odd l) (hn : 3*l ∣ n) (hc : 0 < c)
    (sig : Signed n (-1) f) (zero : Lower n l f)
    (rep : Represents l c (jet n l f 2) X)
    (reg : ∀ i < l, Regular (X i)) (dir : ∀ i < l, Direction (U i))
    (free : Freedom P n l c U) :
    ∃ g, P g ∧ Signed n (-1) (adjust n f g) ∧ Lower n l (adjust n f g) ∧
      ∀ j < 3*l, |project l (jet n l (adjust n f g) 2) j| ≤ 12*(c : ℝ) := by
  obtain ⟨_,_,g,_,_,pg,_,_,_,_,sym,low,peak⟩ := quadratic hl hn hc sig zero rep reg dir free
  exact ⟨g,pg,sym,low,peak⟩

end Reflection
