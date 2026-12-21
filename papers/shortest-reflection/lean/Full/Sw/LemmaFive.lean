import Sw.CloseRows

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Symmetry
namespace Criteria

variable {n m k Q d L r : ℕ} {u w : Biased.Bias n} {x g : Fin n → ℤ}
  {V : Biased.Table n k}

open Spectrum

def retainedCount (k : ℕ) (v : Tag) :=
  min (frame3.count v) (k/(1000*(idx v).totient))

def InList (k : ℕ) (f : Tag → ℕ) (u : Biased.Bias n) : Prop :=
  (fun i => (u i:ℂ)) ∈ Submodule.span ℂ ((Spectrum.restrict n) '' sources frame3 k f)

theorem table_phase (lo : 0 < k) (hi : k ≤ 168781724) (hn : 2^61181 ≤ n)
    (a : Biased.Mode k Q) (t : Columns k 1 V) (c : Close (angles V a)) :
    (∀ i, |angles V a i| < Real.exp (-21000)) ∧
    ∃ U : Seq ℝ, (∀ i : Fin n, U i.val = angles V a i) ∧ act (kept frame3 k) U = 0 := by
  obtain ⟨U,g,h,e⟩ := extends_plain a t lo
  have b : energy n U ≤ 2^82 := by
    rw [energy,←Fin.sum_univ_eq_sum_range]
    simpa only [Close,e] using c
  have y (i) (hi : i < n) : |U i| ≤ 1/2 := by
    have d := centered (angular V a ⟨i,hi⟩)
    rw [←show angles V a ⟨i,hi⟩ = U i from e _]
    exact abs_le.mpr ⟨by rw [neg_div] at d; exact d.1,d.2.le⟩
  obtain ⟨m,W,p,w⟩ := plain_phase lo hi hn h y b
  exact ⟨fun i => by rw [e]; exact m _ i.isLt,W,fun i => (p _ i.isLt).trans (e i).symm,w⟩

theorem lemma_five (r : ℕ) (high : r ≤ 168781723) (hn : 2^61181 ≤ n)
    (anti : Bool) (a : Biased.Mode (r+1) Q)
    (c : Close (angles (readTable anti n (r+1)) a)) :
    let u := angles (readTable anti n (r+1)) a
    (∀ i, |u i| < Real.exp (-21000)) ∧ InList (r+1) frame3.count u ∧
      InList (r+1) (retainedCount (r+1)) u := by
  obtain ⟨p,W,e,h⟩ := table_phase (Nat.succ_pos r) (Nat.succ_le_succ high) hn a (read_columns anti n _) c
  refine ⟨p,?_,?_⟩
  · have z := finite_span (s:=frame3) (f:=frame3.count) (k:=r+1) (a:=W) (n:=n)
      ⟨W,fun _ _ => rfl,act_kill (kept_dvd frame3 _) h⟩
    simpa only [InList,e] using z
  · have z := finite_span (s:=frame3) (f:=retainedCount (r+1)) (k:=r+1) (a:=W) (n:=n)
      ⟨W,fun _ _ => rfl,h⟩
    simpa only [InList,e] using z

end Criteria

end
end Shortest.Frequency
