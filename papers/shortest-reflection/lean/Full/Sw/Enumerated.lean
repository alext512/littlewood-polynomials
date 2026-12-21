import Sw.GridAudit
import Sw.Sieved

open Finset Block14
namespace Grid31

def Wins (w C s : ℕ) (σ : ℤ) (z : Word) :=
  Block w C s σ z ∧ ∑ i ∈ range 31, z i = 0

def mass (a : Candidate) := tot (entry a) 31

def noneLeft (p : Plan) := p.keep.all (fun a => decide (mass a ≠ 0))

def Possible (w C s : ℕ) (σ : ℤ) := ∃ z, Wins w C s σ z

variable {p : Plan} {w C s : ℕ} {σ : ℤ} {z : Word}

theorem Checked.match_one (c : Checked p w C s σ) (q : Probed p 0 (Limit p))
    (m : Block w C s σ z)
    (lt : code p.slots p.bases z p.cut p.rest < Limit p) :
    ∃ a ∈ p.keep, ∀ i < 31, z i = entry a i := by
  have lo := c.cols.proper c.cap m (h:=0) (n:=p.cut) (by omega)
  have hi := c.cols.proper c.cap m (h:=p.cut) (n:=p.rest) le_rfl
  have hit := sieve_covers lo hi (fun r hr => predicts_row c.width c.cols m
    (c.tests r hr))
  have eq := q _ (Nat.zero_le _) lt
  rw [check,Nat.beq_eq] at eq
  rw [eq] at hit
  obtain ⟨a,ha,eh,el⟩ := listed_sound hit
  have g := c.good _ ha
  have u := lo.unique (c.cols.proper c.cap g (by omega)) el
  have v := hi.unique (c.cols.proper c.cap g le_rfl) eh
  refine ⟨a,ha,c.determined m g ?_⟩
  intro i hi'
  by_cases lt' : i < p.cut
  · simpa only [zero_add] using u i lt'
  simpa only [Nat.add_sub_of_le (le_of_not_gt lt')] using v (i-p.cut) (by omega)

theorem Checked.complete (c : Checked p w C s σ) (q : Probed p 0 (Limit p))
    (m : Block w C s σ z) :
    ∃ a ∈ p.keep, (∀ i < 31, z i = entry a i) ∨ (∀ i < 31, z i = -entry a i) := by
  by_cases lt : code p.slots p.bases z p.cut p.rest < Limit p
  · obtain ⟨a,ha,h⟩ := c.match_one q m lt
    exact ⟨a,ha,.inl h⟩
  have h := (c.cols.proper c.cap m (h:=p.cut) (n:=p.rest) le_rfl).complement
  obtain ⟨a,ha,eq⟩ := c.match_one q m.minus (by unfold Limit at *; omega)
  refine ⟨a,ha,.inr fun i hi => ?_⟩
  rw [← eq i hi,Pi.neg_apply,neg_neg]

theorem survivors (c : Checked p w C s σ) (q : Probed p 0 (Limit p))
    (m : Wins w C s σ z) :
    ∃ a ∈ p.keep, mass a = 0 ∧
        ((∀ i < 31, z i = entry a i) ∨ (∀ i < 31, z i = -entry a i)) := by
  obtain ⟨a,ha,eq⟩ := c.complete q m.1
  refine ⟨a,ha,?_,eq⟩
  rw [mass,tot_eq]
  have z0 := m.2
  rcases eq with h|h
  · rwa [sum_congr rfl (fun i hi => h i (mem_range.mp hi))] at z0
  rw [sum_congr rfl (fun i hi => h i (mem_range.mp hi)), sum_neg_distrib] at z0
  omega

theorem excluded (q : Probed p 0 (Limit p)) (c : ready p w C s σ = true)
    (v : noneLeft p = true) : ¬Possible w C s σ := by
  rintro ⟨z,m⟩
  obtain ⟨a,ha,h,_⟩ := survivors (audit c) q m
  rw [noneLeft,List.all_eq_true] at v
  exact of_decide_eq_true (v a ha) h

theorem suitable (a : Candidate) (c : seedTest w C s σ a = true)
    (v : mass a = 0) : Possible w C s σ := by
  rw [mass,tot_eq] at v
  exact ⟨entry a,seed_good c,v⟩

end Grid31
