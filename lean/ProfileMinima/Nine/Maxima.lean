import Nine.Profiles

namespace Nine
open Finset

/-! The maximum over all nine residues, in either reflection convention. -/

variable {g : ℕ} {r : Remainder} {d : Fin 9} {f : Vec → ℤ}

def minimaSet (g : ℕ) (r : Remainder) (reflect : Bool) (f : Vec → ℤ) : Set ℤ :=
  {a | ∃ d, IsLeast (costs g r d reflect f) a}

theorem critical : ∀ r, ∃ c, C r c = worst r := by decide +kernel

theorem cover (g : ℕ) (r : Remainder) (d : Fin 9) (reflect : Bool) :
    ∃ x, Usable g r d reflect x ∧ first x ≤ firstValue g r (worst r) ∧
      (relevant r → mass x ≤ massValue g r 6) := by
  rcases columns d with k|⟨c,m⟩
  · obtain ⟨a,b⟩ := low_costs g r d
    have t := small_cost r 0
    exact ⟨_,⟨low_profile g r k,fun _ => low_mirror _ _ _⟩,a.trans (first_mono _ _ (t.1.trans t.2.1)),
      fun u => (b u).trans (mass_mono _ _ (by decide))⟩
  · refine ⟨_,⟨table_profile g r m,fun _ => table_mirror _ _ _⟩,?_,?_⟩
    · rw [table_first g]
      exact first_mono _ _ (small_cost r c).2.1
    · intro u
      rw [table_mass g u]
      exact mass_mono _ _ (central_cost c).2

theorem well_founded_costs (g : ℕ) (r : Remainder) (d : Fin 9) (reflect : Bool)
    (pos : ∀ x, 0 ≤ f x) : ∃ a, IsLeast (costs g r d reflect f) a := by
  classical
  obtain ⟨x,hx,-⟩ := cover g r d reflect
  have t : ∃ a : ℕ, (a : ℤ) ∈ costs g r d reflect f :=
    ⟨(f x).toNat,x,hx,(Int.toNat_of_nonneg (pos x)).symm⟩
  refine ⟨_,Nat.find_spec t,?_⟩
  rintro a ⟨y,hy,rfl⟩
  have s : ((f y).toNat : ℤ) = f y := Int.toNat_of_nonneg (pos y)
  have := Nat.find_min' t (m := (f y).toNat) ⟨y,hy,s.symm⟩
  omega

theorem both_exist (g : ℕ) (r : Remainder) (d : Fin 9) (reflect : Bool) :
    (∃ a, IsLeast (costs g r d reflect first) a) ∧
    (∃ a, IsLeast (costs g r d reflect mass) a) := by
  have p (x : Vec) : 0 ≤ mass x := by
    rw [mass_parts,central,rightSide,leftSide]
    positivity
  exact ⟨well_founded_costs g _ _ _ (fun x => (p x).trans (mass_first x)),
    well_founded_costs g _ _ _ p⟩

theorem maximum_first (g : ℕ) (r : Remainder) (reflect : Bool) :
    IsGreatest (minimaSet g r reflect first) (firstValue g r (worst r)) := by
  constructor
  · obtain ⟨c,e⟩ := critical r
    rw [← e]
    exact ⟨_,(minima g r (show member c (res (2^c.val)) from Or.inl rfl) reflect).1⟩
  · rintro a ⟨d,h⟩
    obtain ⟨x,u,t,-⟩ := cover g r d reflect
    exact (h.2 (show first x ∈ costs g r d reflect first from ⟨x,u,rfl⟩)).trans t

theorem maximum_mass (g : ℕ) (q : relevant r) (reflect : Bool) :
    IsGreatest (minimaSet g r reflect mass) (massValue g r 6) := by
  constructor
  · exact ⟨_,(minima g r (show member 0 1 from Or.inl rfl) reflect).2 q⟩
  · rintro a ⟨d,h⟩
    obtain ⟨x,u,-,t⟩ := cover g r d reflect
    exact (h.2 (show mass x ∈ costs g r d reflect mass from ⟨x,u,rfl⟩)).trans (t q)

end Nine
