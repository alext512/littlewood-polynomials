import LocalXII.StepPrice

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

variable {m b g : ℕ → ℕ} {D n s : ℕ} {A : ℝ}

/-- The paper permits pricing only the copies that are actually missing. -/
structure Offer (m g : ℕ → ℕ) (D n : ℕ) (A : ℝ) : Prop where
  one : 1 ≤ A
  bound : ∀ s ∈ Icc 1 D, m s < g s → priceAt m n D s ≤ A

theorem offer_all (m g : ℕ → ℕ) (D n : ℕ) : Offer m g D n (amplitude m n D) :=
  ⟨le_max' _ _ (mem_insert_self _ _),fun _ hs _ =>
    le_max' _ _ (mem_insert_of_mem (mem_image_of_mem _ hs))⟩

def shared (m g : ℕ → ℕ) (i : ℕ) := min (m i) (g i)
def bump (m g : ℕ → ℕ) (s : ℕ) := (g s-m s) * s.totient
def before (g : ℕ → ℕ) (s t : ℕ) := if t = s then g t-1 else g t

/-- Last copy in (5), breaking ties by the largest s when going backwards. -/
structure Finish (m g : ℕ → ℕ) (D s : ℕ) : Prop where
  mem : s ∈ Icc 1 D
  more : m s < g s
  peak : ∀ t ∈ Icc 1 D, bump m g t ≤ bump m g s
  tie : ∀ t ∈ Icc 1 D, bump m g t = bump m g s → t ≤ s

theorem finish_exists (need : ∃ t ∈ Icc 1 D, m t < g t) :
    ∃ s, Finish m g D s := by
  obtain ⟨t,ht,more⟩ := need
  let R := Icc 1 D
  let v := R.sup (bump m g)
  obtain ⟨i,hi,eq⟩ := exists_mem_eq_sup R ⟨t,ht⟩ (bump m g)
  let T := R.filter fun j => bump m g j = v
  have ne : T.Nonempty := ⟨i,mem_filter.mpr ⟨hi,eq.symm⟩⟩
  let s := T.max' ne
  obtain ⟨hs,hv⟩ := mem_filter.mp (max'_mem T ne)
  have high (j) (hj : j ∈ R) : bump m g j ≤ bump m g s :=
    (le_sup (f := bump m g) hj).trans_eq hv.symm
  have p : 0 < bump m g t := Nat.mul_pos (Nat.sub_pos_of_lt more)
    (Nat.totient_pos.mpr (mem_Icc.mp ht).1)
  have higher := p.trans_le (high t ht)
  have mm : m s < g s := by
    by_contra hn
    simp [bump,show g s - m s = 0 by omega] at higher
  exact ⟨s,hs,mm,high,fun j hj he => le_max' T _ (mem_filter.mpr ⟨hj,he.trans hv⟩)⟩

theorem Finish.budget (e : Finish m g D s) (t : ℕ) (ht : t ∈ Icc 1 D) :
    before g s t * t.totient ≤ m t * t.totient + (before g s s-m s+1)*s.totient := by
  have le : before g s t ≤ g t := by unfold before; split <;> omega
  have at_s : before g s s - m s + 1 = g s - m s := by
    have := e.more
    simp only [before,if_true]
    omega
  rw [at_s]
  have sum : g t ≤ m t + (g t-m t) := by omega
  refine (Nat.mul_le_mul_right _ (le.trans sum)).trans ?_
  rw [add_mul]
  exact Nat.add_le_add_left (e.peak t ht) _

theorem Finish.share (e : Finish m g D s) : shared m (before g s) = shared m g := by
  funext i
  simp only [before,shared]
  split
  next h => subst i; have := e.more; omega
  rfl

theorem Finish.offer (_e : Finish m g D s) (o : Offer m g D n A) :
    Offer m (before g s) D n A := by
  refine ⟨o.one,fun i hi more => o.bound _ hi (more.trans_le ?_)⟩
  unfold before
  split <;> omega

theorem Finish.payment (e : Finish m g D s) (o : Offer m g D n A)
    (long : 100*D^7 ≤ n) (fits : g s ≤ D) :
    charge (before g s) D n s ≤ 4 * (D:ℝ)^8 * A := by
  have le : m s ≤ before g s s ∧ before g s s ≤ D := by
    simp only [before,if_true]
    have := e.more
    omega
  exact charge_cap e.mem (Nat.add_sub_of_le le.1).symm le.2 e.budget long
    (o.bound _ e.mem e.more)

end
end LocalXII
