import Transport.Sites

/-! Addressing distinct orbits suffices to realize all the requested
orientations simultaneously, leaving every other multiplier positive. -/
namespace Transport

variable {d : ℕ} {B G : Type*}

def needed (D : Layout B G d) (a : Address D.A d) : ℤ :=
  desired D a * parity (D.target a).2

noncomputable def orient (D : Layout B G d) : G → ℤ :=
  Function.extend (label D) (needed D) (fun _ => 1)

theorem default_positive (D : Layout B G d) {g : G} (hg : g ∉ Set.range (label D)) :
    orient D g = 1 :=
  Function.extend_apply' (needed D) (fun _ => 1) g hg

variable {D : Layout B G d}

theorem set_orientation (hd : Fits D) (a : Address D.A d) :
    orient D (label D a) = needed D a :=
  hd.separate.extend_apply (needed D) (fun _ => 1) a

theorem has_orientation (hd : Fits D) : Oriented D (orient D) := by
  constructor
  · intro g
    by_cases hg : g ∈ Set.range (label D)
    · obtain ⟨a, rfl⟩ := hg
      rw [set_orientation hd]
      exact sign_mul (sign_mul (odd_sign (hd.odd a.1.1)) (parity_unit a.2.val))
        (parity_unit (D.target a).2)
    · exact Or.inl (default_positive D hg)
  · intro a
    change orient D (label D a) * parity (D.target a).2 = desired D a
    rw [set_orientation hd, needed, mul_assoc, sign_square (parity_unit _), mul_one]

theorem orientation_forced {w : G → ℤ} (hw : Oriented D w) (a : Address D.A d) :
    w (label D a) = needed D a := by
  unfold needed
  rw [← hw.2 a, initial, mul_assoc, sign_square (parity_unit _), mul_one]
  rfl

theorem orientation_iff (hd : Fits D) (w : G → ℤ) :
    (Oriented D w ∧ ∀ g ∉ Set.range (label D), w g = 1) ↔ w = orient D := by
  constructor
  · rintro ⟨hw, hfree⟩
    funext g
    by_cases hg : g ∈ Set.range (label D)
    · obtain ⟨a, rfl⟩ := hg
      exact (orientation_forced hw a).trans (set_orientation hd a).symm
    · exact (hfree g hg).trans (default_positive D hg).symm
  · rintro rfl
    exact ⟨has_orientation hd, fun _ hg => default_positive D hg⟩

end Transport
