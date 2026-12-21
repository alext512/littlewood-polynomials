import Transport.Accounting
import Transport.Orientation

/-! A single orientation, hence a single assignment, serves every degree.
Literal word indexing only enters the last two results. -/
namespace Transport

variable {d k n : ℕ} {B G : Type*} {D : Layout B G d}

theorem source_sign (D : Layout B G d) (w : G → ℤ) (b : B) :
    signs D w (.inl b) = (D.A b).sign := rfl

theorem flip_sign {w : G → ℤ} (hw : Oriented D w) (a : Address D.A d) :
    signs D w (.inr (D.target a)) = -((D.A a.1.1).sign * parity a.2.val) := by
  change after D w (D.target a) = -desired D a
  rw [at_hit, hw.2 a]

theorem keep_sign (D : Layout B G d) (w : G → ℤ) (u : Good G d)
    (hu : u ∉ Set.range D.target) :
    signs D w (.inr u) = w u.1 * parity u.2 :=
  untouched D w u hu

/-- An indexing is precisely the supplied partition of the word with the
integer coordinates respected. In particular there are no repeated sites. -/
structure Indexing (D : Layout B G d) (n : ℕ) where
  number : Site B G d ≃ Fin n
  location : ∀ u, position D u = indices (number u)

noncomputable def word (e : Indexing D n) (w : G → ℤ) (i : Fin n) : ℤ :=
  signs D w (e.number.symm i)

theorem word_at (e : Indexing D n) (w : G → ℤ) (u : Site B G d) :
    word e w (e.number u) = signs D w u := by simp [word]

variable [Fintype B] [Fintype G]

/-- Simultaneous recovery on disjoint sites. No choice of orientation
or assumption of its consistency is required from the caller. -/
theorem simultaneous (hd : Fits D) (hk : k + 1 < d.choose 2) :
    (Oriented D (orient D) ∧ ∀ g ∉ Set.range (label D), orient D g = 1) ∧
    (∀ u, Sign (signs D (orient D) u)) ∧
    ∀ h ≤ k + 1, moment D (orient D) h = ∑ b, D.A b * D.source b ^ h :=
  ⟨(orientation_iff hd _).mpr rfl, signs_unit hd (has_orientation hd),
    fun _ hh => transfer hd (has_orientation hd) (lt_of_le_of_lt hh hk)⟩

theorem reindexed (e : Indexing D n) (w : G → ℤ) (h : ℕ) :
    (∑ i, word e w i * indices i ^ h) = moment D w h := by
  symm
  unfold moment
  apply Fintype.sum_equiv e.number
  intro u
  rw [word_at, e.location u]

/-- The paper's finite implication on literal indices, including all
initial, flipped and unaddressed sign rules. -/
theorem word_transfer (hd : Fits D) (e : Indexing D n) (hk : k + 1 < d.choose 2) :
    ∃ v : Fin n → ℤ,
      (∀ i, v i = 1 ∨ v i = -1) ∧
      (∀ b, v (e.number (.inl b)) = (D.A b).sign) ∧
      (∀ a, v (e.number (.inr (D.target a))) = -((D.A a.1.1).sign * parity a.2.val)) ∧
      (∀ u ∉ Set.range D.target, v (e.number (.inr u)) = orient D u.1 * parity u.2) ∧
      ∀ h ≤ k + 1, (∑ i, v i * (i.val : ℤ) ^ h) = ∑ b, D.A b * D.source b ^ h := by
  obtain ⟨⟨hw, _⟩, hs, ht⟩ := simultaneous hd hk
  refine ⟨word e (orient D), fun i => hs (e.number.symm i), ?_, ?_, ?_, ?_⟩
  · intro b
    rw [word_at, source_sign]
  · intro a
    rw [word_at, flip_sign hw]
  · intro u hu
    rw [word_at, keep_sign D _ u hu]
  · intro h hh
    exact (reindexed e _ h).trans (ht h hh)

end Transport
