import Sw.ReadJoint
import Sw.TuneNumber
import Sw.Minimum

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Symmetry
variable {s : Frame} {n m k G r d q L : ℕ} {u v w : Biased.Bias n}
  {x y g : Fin n → ℤ} {V : Biased.Table n d} {a : Biased.Mode d L}
  {z : Seq ℝ} {A : ℤ[X]} {bad : Finset ℕ}

open Reflection Sieve
variable {S : ℤ[X]} {f : Word}

theorem Ready.establish (t : Ready s r n S A z)
    (e : (X-1)^(r+1) ∣ poly n f - A)
    (c : X^s.Q-1 ∣ poly n f - A) :
    Exact n r f ∧ X^s.Q-1 ∣ S - poly n f := by
  apply And.intro
  · rw [exact_iff]
    refine ⟨?_,fun h => t.sharp ?_⟩
    · have h := dvd_add ((pow_dvd_pow _ (Nat.le_succ r)).trans e) t.zeros
      rwa [sub_add_cancel] at h
    have q := dvd_sub h e
    rwa [sub_sub_cancel] at q
  have q := dvd_sub t.cycle c
  convert q using 1
  ring

theorem Ready.force (t : Ready s r n S A z)
    (h : Survey s (r+1) n G) (l : s.Q ≤ 2^25)
    {w : Seq ℝ} (a : Aligned s (r+1) n w A) (b : Available n w bad) :
    ∃ f, Signs n f ∧ Exact n r f ∧ X^s.Q-1 ∣ S - poly n f ∧
      ∀ i < n, |w i|=1 → (f i:ℝ)=w i := by
  obtain ⟨y,e⟩ := h.joint l a b t.odd
  obtain ⟨g,o,c,fixed⟩ := e.realizes t.len
  have x := t.establish o c
  exact ⟨_,g,x.1,x.2,fixed⟩

theorem Ready.exists_word (t : Ready s r n S A z)
    (h : Survey s (r+1) n G) (l : s.Q ≤ 2^25) :
    ∃ f, Signs n f ∧ Exact n r f ∧ X^s.Q-1 ∣ S - poly n f := by
  have b := Available.empty (n:=n) (w:=z) (fun i _ => (t.flat i).trans (by norm_num))
  obtain ⟨f,g,o,c,_⟩ := t.force h l t.equal b
  exact ⟨f,g,o,c⟩

set_option exponentiation.threshold 6000000

theorem exact_triple (lo : 1028811986701 ≤ r) (hi : r ≤ 1028812403774) :
    ∃ f, Signs (3*large) f ∧ Exact (3*large) r f ∧
      X^frame31.Q-1 ∣ lead - poly (3*large) f := by
  obtain ⟨_,_,a⟩ := critical_ready lo hi
  exact a.exists_word (large_survey (by omega) (by omega)
    (large_binary.trans (Nat.le_mul_of_pos_left _ (by decide)))) (by decide)

theorem every_failure (lo : 1028812373984 ≤ r) (hi : r ≤ 1028812403774) :
    Failure (3*large) r ∧ ∀ m, Flexible r m → 4*large ≤ m := by
  obtain ⟨f,s,o,_⟩ := exact_triple (le_trans (by decide) lo) hi
  refine ⟨sufficient_exact lo ⟨f,s,o⟩,?_⟩
  rintro m ⟨p,g,j,u,y⟩
  exact (lower_large lo p j u).2 y

end
end Shortest.Frequency
