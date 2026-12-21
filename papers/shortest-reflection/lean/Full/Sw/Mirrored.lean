import Sw.HalfRead
import Sw.ReadyWord

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Symmetry
variable {s : Frame} {n m k G r d q L : ℕ} {σ : ℤ} {A S : ℤ[X]} {z : Seq ℝ}
  {bad : Finset ℕ} {x y g : Fin m → ℤ}
  {w : Biased.Bias (m+m)} {u : Biased.Bias m}
  {V : Biased.Table (m+m) d} {a : Biased.Mode d L}

open Reflection

theorem transfer_fold {f : Shortest.Word} {S' : ℤ[X]}
    (t : Ready s r n S A z) (sym : SymCycle n r s.Q S)
    (id : C (2:ℤ)*S' = A + flipAt (n-1) r A)
    (e : (X-1)^(r+1) ∣ poly n f - S')
    (c : X^s.Q-1 ∣ poly n f - S') :
    Exact n r f ∧ X^s.Q-1 ∣ S - poly n f := by
  obtain ⟨l,u⟩ := flip_order t.len t.zeros t.sharp id
  constructor
  · rw [exact_iff]
    refine ⟨?_,fun h => u ?_⟩
    · simpa only [sub_add_cancel] using dvd_add ((pow_dvd_pow _ (Nat.le_succ r)).trans e) l
    simpa only [sub_sub_cancel] using dvd_sub h e
  have a := dvd_sub (sym.mean s.qpos t.len t.cycle id) c
  convert a using 1
  ring

theorem Ready.reflect_force (t : Ready s r (m+m) S A z)
    (sym : SymCycle (m+m) r s.Q S)
    (p : Paired (m+m) r A)
    (h : Survey s (r+1) (m+m) G) (l : s.Q ≤ 2^25)
    {w : Seq ℝ} (a : Aligned s (r+1) (m+m) w A) (b : Available (m+m) w bad)
    (fixed : ∀ i < m+m, |w i|=1 → w (turn (m+m) i) = ((-1:ℤ)^r:ℤ)*w i) :
    ∃ f, Signs (m+m) f ∧ Exact (m+m) r f ∧ X^s.Q-1 ∣ S - poly (m+m) f ∧
      Prescribed (m+m) r f ∧ ∀ i < m+m, |w i|=1 → (f i:ℝ)=w i := by
  have sg := sign_cases r
  obtain ⟨y,e⟩ := h.compressed l sg a b t.odd p.integral
  have j := e.read_half
  have y' := transfer_fold t sym (p.identity t.len) j.1 j.2
  refine ⟨_,doubled_signs sg e.sign,y'.1,y'.2,doubled_signed sg y,?_⟩
  have f := e.forced_pair sg (by
    intro i hi
    rw [traceAt,rev_val]
    exact fixed _ i.isLt hi)
  intro i hi g
  rw [extendFin,dif_pos hi]
  exact f ⟨i,hi⟩ g

theorem Ready.reflects (t : Ready s r n S A z) (even : Even n)
    (sym : SymCycle n r s.Q S) (p : Paired n r A)
    (h : Survey s (r+1) n G) (l : s.Q ≤ 2^25) :
    ∃ f, Signs n f ∧ Exact n r f ∧ X^s.Q-1 ∣ S - poly n f ∧ Prescribed n r f := by
  obtain ⟨m,rfl⟩ := even
  have b := Available.empty (n:=m+m) (w:=z) (fun i _ => (t.flat i).trans (by norm_num))
  obtain ⟨f,w,g,u,d,_⟩ := t.reflect_force sym p h l t.equal b (by
    intro i _ z
    have q := t.flat i
    rw [z] at q
    norm_num at q)
  exact ⟨f,w,g,u,d⟩

end
end Shortest.Frequency
