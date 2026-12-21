import Sw.FirstIndex
import Sw.Tail31
import Sw.Table31

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Grid31 Sieve Reflection
set_option exponentiation.threshold 6000000

variable {h n i s ρ r : ℕ} {σ : ℤ} {z f : Word} {a b : Bool}

theorem lines (h : ℕ) (p : 0 < h) : GridLine h := by
  rcases Nat.lt_or_ge h 23 with l|u
  · exact Grid31.table p (by omega)
  exact Grid31.tail u

/-- Sharp at every multiple and globally, for all 893,730 requests.
The sparse prescription conclusion is separate. -/
theorem order_table (q : 0 < s) (st : s < 31) (l : ρ < 29791) :
    let r := wide_order s ρ
    (∀ h, 0 < h → ∀ a b,
      Reflection.Possible r a b (h*large) ↔ s ≤ score h r b) ∧
    (∀ h, 0 < h → (Flexible r (h*large) ↔ s ≤ freeScore h)) ∧
    (∀ b, ∃ i, First (fun h => score h r b) s i ∧ Requested r b (i*large)) ∧
    (∃ i, First freeScore s i ∧ Least (Flexible r) (i*large)) ∧
    ∀ n f, Signs n f → Vanishes n r f → n ≤ showUntil s*large → large ∣ n :=
  ⟨fun h hp _ _ => by_score hp q st l (lines h hp),
   fun h hp => free_criterion hp q st l (lines h hp),
   requested_of q st l lines,flexible_of q st l lines,fun _ _ => compulsory q st l⟩

theorem first_eq {pay : ℕ → ℕ} (a : First pay s i) (b : First pay s h) : i=h :=
  Nat.le_antisymm (a.2 _ b.1) (b.2 _ a.1)

theorem one_time (n : ℕ) (g : Requested r false (1*n)) : Requested r false n := by
  rwa [one_mul] at g

theorem doubled_minima (q : 0 < s) (st : s ≤ 3) (l : ρ < 29791)
    (e : wide_order s ρ % 2 = 0) :
    Requested (wide_order s ρ) false large ∧ Requested (wide_order s ρ) true (2*large) := by
  have t := (order_table q (by omega) l).2.2.1
  obtain ⟨i,f,v⟩ := t false
  obtain ⟨j,g,w⟩ := t true
  have i1 : i=1 := first_eq f ⟨⟨by decide,st.trans (show 3 ≤ anyRate 1 by decide)⟩,
    fun _ h => h.1⟩
  have sig (h : ℕ) : score h (wide_order s ρ) true = palRate h := by simp [score,e]
  have z : First (fun h => score h (wide_order s ρ) true) s 2 := by
    refine ⟨⟨by decide,?_⟩,?_⟩
    · change s ≤ score 2 (wide_order s ρ) true
      rw [sig]
      exact st.trans (show 3 ≤ palRate 2 by decide)
    intro h hh
    have hh' : s ≤ score h (wide_order s ρ) true := hh.2
    rw [sig] at hh'
    have h0 := hh.1
    rcases Nat.eq_or_lt_of_le h0 with e'|lt
    · rw [←e',show palRate 1=0 by decide] at hh'
      omega
    exact lt
  have j2 : j=2 := first_eq g z
  subst i
  subst j
  exact ⟨one_time large v,w⟩

def Maximum (h r : ℕ) :=
  Reflection.Possible r true false (h*large) ∧ ¬Reflection.Possible (r+1) false false (h*large)

theorem peak_index (hp : 0 < h) (e : anyRate h=s) (p : 0 < s) (lt : s < 30) :
    Maximum h (wide_order s 29790) := by
  constructor
  · exact (by_score hp p (by omega) (by decide : 29790 < 29791) (lines h hp)).mpr e.ge
  rw [show wide_order s 29790 + 1 = wide_order (s+1) 0 by unfold wide_order; omega]
  intro f
  have a := (by_score hp (Nat.succ_pos s) (by omega) (by decide : 0 < 29791)
    (lines h hp)).mp f
  change s+1 ≤ anyRate h at a
  omega

theorem drop_at_eleven :
    Maximum 10 (wide_order 23 29790) ∧ Maximum 11 (wide_order 22 29790) ∧
      wide_order 22 29790 < wide_order 23 29790 :=
  ⟨peak_index (by decide) (by decide) (by decide) (by decide),
   peak_index (by decide) (by decide) (by decide) (by decide), by decide⟩

end
end Shortest.Frequency
