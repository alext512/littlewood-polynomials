import Sw.RowLaw

open Finset Block14
namespace Grid31

def seedTest (w C s : ℕ) (σ : ℤ) (a : Candidate) : Bool :=
  every (fun i => decide (|entry a i| ≤ (C:ℤ) ∧
    entry a i%2 = (if i < w then 1 else 0))) 31 &&
  every (fun b => decide (tot (fun i => (bin i b:ℤ)*entry a i) 31 % 31 = 0)) s &&
  (decide (σ = 0) || every (fun i => decide (entry a (mate w i) = σ * entry a i)) 31)

def onsite (p : Plan) (i : ℕ) :=
  (List.range (p.cut+p.rest)).any (fun j => nth p.slots j == i) ||
  p.rows.any (fun r => r.site == i)

def treated (p : Plan) (w : ℕ) (σ : ℤ) (i : ℕ) :=
  onsite p i || (decide (σ ≠ 0) && onsite p (mate w i)) ||
  decide (σ = -1 ∧ mate w i = i)

def ready (p : Plan) (w C s : ℕ) (σ : ℤ) :=
  (((decide (w ≤ 31 ∧ C < 31) && basisTest p.slots p.bases (p.cut+p.rest) w C) &&
    p.rows.all (rowTest w C s σ p.slots (p.cut+p.rest))) &&
    every (treated p w σ) 31) && p.keep.all (seedTest w C s σ)

structure Checked (p : Plan) (w C s : ℕ) (σ : ℤ) : Prop where
  width : w ≤ 31
  cap : C < 31
  cols : Basis p.slots p.bases (p.cut+p.rest) w C
  tests : ∀ r ∈ p.rows, rowTest w C s σ p.slots (p.cut+p.rest) r = true
  cover : ∀ i < 31, treated p w σ i = true
  good : ∀ a ∈ p.keep, Block w C s σ (entry a)

variable {p : Plan} {w C s i : ℕ} {σ : ℤ} {z z' : Word}

theorem seed_good {a : Candidate} (v : seedTest w C s σ a = true) :
    Block w C s σ (entry a) := by
  simp only [seedTest,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at v
  constructor
  · intro i hi
    have e := of_decide_eq_true (every_eq v.1.1 i hi)
    exact e
  · intro b hb
    have := of_decide_eq_true (every_eq v.1.2 b hb)
    simpa only [tot_eq,bin_eq,← Int.dvd_iff_emod_eq_zero,moment] using this
  · rcases v.2 with h|h
    · exact .inl h
    exact .inr (fun i hi => of_decide_eq_true (every_eq h i hi))

theorem audit (v : ready p w C s σ = true) : Checked p w C s σ := by
  simp only [ready,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at v
  obtain ⟨⟨⟨⟨⟨hw,hc⟩,b⟩,t⟩,cover⟩,good⟩ := v
  exact ⟨hw,hc,basis_in b,t,every_eq cover,fun a ha => seed_good (good a ha)⟩

theorem same_entry (cap : C < 31) {x y : ℤ} (a : Position w C i x) (b : Position w C i y)
    (e : x ≡ y [ZMOD 31]) : x = y := by
  simp only [Position,abs_le,Int.ModEq] at a b e
  omega

theorem Checked.agree (c : Checked p w C s σ) (m : Block w C s σ z)
    (m' : Block w C s σ z')
    (base : ∀ i < p.cut+p.rest, z (nth p.slots i) = z' (nth p.slots i))
    (h : onsite p i = true) : z i = z' i := by
  simp only [onsite,Bool.or_eq_true,List.any_eq_true,List.mem_range,beq_iff_eq] at h
  rcases h with ⟨j,hj,rfl⟩ | ⟨r,hr,rfl⟩
  · exact base j hj
  have v := c.tests r hr
  have site : r.site < 31 := by
    simp only [rowTest,Bool.and_eq_true,decide_eq_true_eq] at v
    exact v.1.1
  have eq : part p.slots r.weights z 0 (p.cut+p.rest) =
      part p.slots r.weights z' 0 (p.cut+p.rest) := by
    simp only [part,zero_add]
    refine sum_congr rfl fun j hj => ?_
    rw [base j (mem_range.mp hj)]
  have l := (predicts_row c.width c.cols m v).1
  have u := (predicts_row c.width c.cols m' v).1
  rw [eq] at l
  exact same_entry c.cap (m.pos _ site) (m'.pos _ site) (l.symm.trans u)

theorem Checked.determined (c : Checked p w C s σ) (m : Block w C s σ z)
    (m' : Block w C s σ z')
    (base : ∀ i < p.cut+p.rest, z (nth p.slots i) = z' (nth p.slots i)) :
    ∀ i < 31, z i = z' i := by
  intro i hi
  have h := c.cover i hi
  simp only [treated,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with (v | ⟨ne,v⟩) | ⟨ne,v⟩
  · exact c.agree m m' base v
  · have t := c.agree m m' base v
    rw [m.law.resolve_left ne i hi,m'.law.resolve_left ne i hi] at t
    exact mul_left_cancel₀ ne t
  · have e := m.law.resolve_left (by omega) i hi
    have f := m'.law.resolve_left (by omega) i hi
    rw [v,ne,neg_one_mul] at e f
    omega

end Grid31
