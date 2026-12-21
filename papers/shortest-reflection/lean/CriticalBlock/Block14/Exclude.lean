import Block14.Second
import Block14.Negative

namespace Block14

theorem two (z : Word) : ¬ Modular 28 2 z := by
  intro m
  exact excluded ⟨.inl rfl,by decide,by decide⟩ m (.inl rfl) second_valid second_mask

theorem no_minus {z : Word} (h : Modular 20 4 z) : ¬ Reflects 20 (-1) z := by
  intro s
  exact excluded ⟨.inr rfl,by decide,by decide⟩ h (.inr s) negative_valid negative_mask

end Block14
