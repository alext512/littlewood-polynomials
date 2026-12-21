import Sw.SmallConclusion

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Reflection Sieve
variable {r n k i : ℕ} {u f : Word} {a b : Bool}

theorem resolve_fours (r : ℕ) (a b : Bool) :
    ∃ n, Least (Possible r a b) n ∧ n ≤ 2^r := by
  classical
  obtain ⟨f,s,o,p,_⟩ := Little.thue r
  have t : Possible r a b (2^r) := ⟨by positivity,_,s,o.1,fun _ => o.2,fun _ => p⟩
  have e : ∃ n, Possible r a b n := ⟨_,t⟩
  exact ⟨Nat.find e,⟨Nat.find_spec e,fun _ h => Nat.find_min' e h⟩,Nat.find_min' e t⟩

theorem compared {m : ℕ} (a : Bool)
    (base : Least (Possible r a false) n) (pal : Least (Possible r a true) m) :
    n ≤ m ∧ m ≤ 2*n := by
  refine ⟨base.2 _ ?_,pal.2 _ base.1.double⟩
  obtain ⟨x,g,s,o,t,_⟩ := pal.1
  exact ⟨x,g,s,o,t,by simp⟩

theorem sharp_doubling (a : Bool) :
    (∀ r, ∃ n m, Least (Possible r a false) n ∧ Least (Possible r a true) m ∧
        n ≤ m ∧ m ≤ 2*n) ∧
    (∀ r, 168779537 ≤ r → r ≤ Little.H → Even r →
      Least (Possible r a false) small ∧ Least (Possible r a true) (2*small)) := by
  constructor
  · intro r
    obtain ⟨n,t,_⟩ := resolve_fours r a false
    obtain ⟨m,z,_⟩ := resolve_fours r a true
    exact ⟨n,m,t,z,compared a t z⟩
  intro r lo hi ev
  obtain ⟨g,p⟩ := Little.high_minima.1 r lo hi
  rw [if_neg (by rw [Nat.even_iff] at ev; omega : r%2 ≠ 1)] at p
  cases a
  · exact ⟨g.1,p.1⟩
  exact ⟨g.2,p.2⟩

theorem order_two_example :
    ∃ f, Signs 8 f ∧ poly 8 f = (1-X)*(1-X^2)*(1-X^4) ∧ Exact 8 3 f ∧
      Vanishes 8 2 f ∧ EitherSign 8 f ∧ ¬Prescribed 8 2 f := by
  obtain ⟨f,s,o,p,g⟩ := Little.thue 3
  have e : EitherSign 8 f := (exact_either o).mpr p
  refine ⟨f,s,?_,o,o.1.lower (by decide),e,fun h => ?_⟩
  · change poly (2^3) f = _
    rw [g]
    norm_num [prod_range_succ]
  have z : ((-1:ℤ)^2) = (-1)^3 := o.sign h
  exact (by decide : ¬((-1:ℤ)^2) = (-1)^3) z

end
end Shortest.Frequency
