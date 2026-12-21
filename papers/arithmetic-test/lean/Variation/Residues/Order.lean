import Residues.Average

open Finset
namespace Residues
noncomputable section

/-- Apply the averages from the head of the list to its tail. -/
def chain {K : Type*} [Field K] (J : ℕ) : List ℕ → Seq K → Seq K
  | [], u => u
  | m::ms, u => chain J ms (average J m u)

def Positive (ms : List ℕ) := ∀ n ∈ ms, 0 < n

def Fixed {K : Type*} (J : ℕ) (T : ℤ → K) :=
  ∀ x d, T (site J x d) = T x

variable {K : Type*} {J m : ℕ} {ms : List ℕ} {T : ℤ → K}

theorem per_step (h : ∀ i, T (i+J) = T i) : Fixed J T := by
  intro i d
  induction d with
  | zero => simp [site]
  | succ d ih =>
    rw [show site J i (d+1) = site J i d + J by
      simp only [site,Nat.succ_mul,Nat.cast_add,add_assoc], h, ih]

theorem fixed_res {r : ℕ} (hr : 0 < r) (hd : r ∣ J) (t : ℕ → K) :
    Fixed J (fun i => t (res r i)) :=
  fun i d => congrArg t (retained hr hd d i)

variable [Field K]

theorem fixed_scale (h : Fixed J T) (c : K) :
    Fixed J (fun i => T i * c) := by
  intro i d
  exact congrArg (· * c) (h i d)

theorem tail_positive {n : ℕ} (h : Positive (n::ms)) : Positive ms :=
  fun m hm => h m (List.mem_cons_of_mem _ hm)

/-- Any designated averaging factor can be used last. -/
theorem take_last (J : ℕ) (mem : m ∈ ms) :
    ∃ rest : List ℕ, (∀ a ∈ rest, a ∈ ms) ∧
      ∀ (u : Seq K) (f : ℤ → K), score (chain J ms u) f =
        score (chain J rest u) (pull J m f) := by
  induction ms with
  | nil => simp at mem
  | cons n ns ih =>
    rcases List.mem_cons.mp mem with e0|e
    · subst m
      refine ⟨ns,fun _ ha => List.mem_cons_of_mem _ ha,?_⟩
      intro u f
      have move : ∀ (l : List ℕ) (v : Seq K) (g : ℤ → K),
          score (chain J l (average J n v)) g =
          score (chain J l v) (pull J n g) := by
        intro l
        induction l with
        | nil => exact fun _ _ => duality _ _ _ _
        | cons a l ihl =>
          intro v g
          have comm : average J a (average J n v) = average J n (average J a v) := by
            ext j
            rw [← score_select, ← score_select (average J n (average J a v)), duality,
              duality,duality,duality,pull_commute J n a]
          rw [chain,comm,chain,ihl]
      exact move ns u f
    · obtain ⟨l,sub,eq⟩ := ih e
      refine ⟨n::l,?_,fun u f => eq (average J n u) f⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl|inl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (sub a inl)

variable [CharZero K]

theorem pull_fixed (h : Fixed J T) (hm : 0 < m) : pull J m T = T := by
  funext x
  have pos : (m:K) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  simp only [pull,h x,sum_const,card_range,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ pos

theorem keeps (h : Fixed J T) (pos : Positive ms) (u : Seq K) :
    score (chain J ms u) T = score u T := by
  induction ms generalizing u with
  | nil => rfl
  | cons n ns ih =>
    rw [chain,ih (tail_positive pos),duality,pull_fixed h (pos _ List.mem_cons_self)]

theorem extract {f : ℤ → K} (mem : m ∈ ms) (pos : Positive ms)
    (test : pull J m f = T) (h : Fixed J T) (u : Seq K) :
    score (chain J ms u) f = score u T := by
  obtain ⟨rest,sub,eq⟩ := take_last (K := K) J mem
  rw [eq,test,keeps h (fun a ha => pos a (sub a ha))]

end
end Residues
