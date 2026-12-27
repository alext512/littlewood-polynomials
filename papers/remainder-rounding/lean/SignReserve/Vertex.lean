import SignReserve.Direction
import SignReserve.Box

namespace SignReserve
open Finset
noncomputable section

variable {r : ℕ} {S : Finset ℕ} {V : ℕ → ZV r} {f : ℕ → ℝ} {a : RV r}

/-- A sequence of boundary moves on free coordinates. Each uses one dependence
and the first positive time at which a moving coordinate reaches a wall. -/
inductive Moves (V : ℕ → ZV r) (S : Finset ℕ) :
    ℕ → (ℕ → ℝ) → (ℕ → ℝ) → Prop
  | stop (f) : Moves V S 0 f f
  | step {k : ℕ} (f c g : ℕ → ℝ) (i : ℕ)
      (supp : ∀ j, c j ≠ 0 → j ∈ interior S f)
      (zero : ∑ j ∈ S, c j • realCol V j = 0)
      (ne : c i ≠ 0)
      (first : ∀ j, c j ≠ 0 → boundaryTime (f i) (c i) ≤ boundaryTime (f j) (c j))
      (next : Moves V S k (fun j => f j + boundaryTime (f i) (c i)*c j) g) :
      Moves V S (k+1) f g

theorem move {c : ℕ → ℝ} {i : ℕ} (cap : ∀ j ∈ S, |f j| ≤ 1)
    (supp : ∀ j, c j ≠ 0 → j ∈ interior S f)
    (ne : c i ≠ 0)
    (first : ∀ j, c j ≠ 0 → boundaryTime (f i) (c i) ≤ boundaryTime (f j) (c j)) :
    let g (j) := f j + boundaryTime (f i) (c i)*c j
    (∀ j ∈ S, |g j| ≤ 1) ∧ (interior S g).card < (interior S f).card := by
  intro g
  have int (j) (hj : c j ≠ 0) : |f j| < 1 := (mem_filter.mp (supp j hj)).2
  obtain ⟨pos,eq,_⟩ := boundaryTime_spec (int i ne) ne
  constructor
  · intro j hj
    by_cases hz : c j = 0
    · simpa only [g,hz,mul_zero,add_zero] using cap j hj
    · exact (boundaryTime_spec (int j hz) hz).2.2 _ pos.le (first j hz)
  · apply card_lt_card
    refine ⟨fun j hj => ?_,fun le => ?_⟩
    · by_cases hz : c j = 0
      · obtain ⟨js,sm⟩ := mem_filter.mp hj
        exact mem_filter.mpr ⟨js, by simpa only [g,hz,mul_zero,add_zero] using sm⟩
      · exact supp j hz
    · have a : |g i| < 1 := (mem_filter.mp (le (supp i ne))).2
      exact (ne_of_lt a) eq

theorem reduce (cap : ∀ i ∈ S, |f i| ≤ 1)
    (rep : ∑ i ∈ S, f i • realCol V i = a)
    (m : ℕ) (budget : (interior S f).card ≤ m + r) :
    ∃ k g, k ≤ m ∧ Moves V S k f g ∧ (∀ i ∈ S, |g i| ≤ 1) ∧
      ∑ i ∈ S, g i • realCol V i = a ∧ (interior S g).card ≤ r := by
  classical
  induction m generalizing f with
  | zero =>
    exact ⟨0,f,le_rfl,.stop f,cap,rep,by simpa using budget⟩
  | succ m ih =>
    by_cases done : (interior S f).card ≤ r
    · exact ⟨0,f,Nat.zero_le _,.stop f,cap,rep,done⟩
    obtain ⟨c,supp,⟨j,nz⟩,zero⟩ := dependence V (filter_subset _ _) (lt_of_not_ge done)
    let T := S.filter fun i => c i ≠ 0
    have mem (i) (hi : c i ≠ 0) : i ∈ T :=
      mem_filter.mpr ⟨(mem_filter.mp (supp i hi)).1,hi⟩
    obtain ⟨i,hi,first⟩ := T.exists_min_image (fun x => boundaryTime (f x) (c x)) ⟨j,mem j nz⟩
    have ne := (mem_filter.mp hi).2
    have early (k) (hk : c k ≠ 0) := first k (mem k hk)
    obtain ⟨cap',lt⟩ := move cap supp ne early
    have eq : ∑ k ∈ S, (f k + boundaryTime (f i) (c i) * c k) • realCol V k = a := by
      simp only [add_smul,mul_smul,sum_add_distrib,← Finset.smul_sum,zero,smul_zero,add_zero,rep]
    obtain ⟨k,g,num,path,ok,out,small⟩ := ih cap' eq (by omega)
    exact ⟨k+1,g,Nat.succ_le_succ num,.step f c g i supp zero ne early path,ok,out,small⟩

theorem Box.sparse (p : Box V S 1 a) :
    ∃ f : ℕ → ℝ, (∀ i ∈ S, |f i| ≤ 1) ∧
      ∑ i ∈ S, f i • realCol V i = a ∧ (interior S f).card ≤ r := by
  obtain ⟨f,cap,eq⟩ := p
  obtain ⟨_,g,_,_,ok,out,small⟩ := reduce cap eq ((interior S f).card-r) (by omega)
  exact ⟨g,ok,out,small⟩

end
end SignReserve
