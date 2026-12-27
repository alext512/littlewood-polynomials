import LocalXII.AdviceTape

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Advice
open SignReserve Spec Resources
variable {n d k u v b w a c i j : ℕ} {L G : ℤ[X]} {mode : Option ℤ}

def moment (t : Tape w) (j : ℕ) := ∑ i ∈ range w, digit t i * (i.choose j:ℤ)

def check (k : ℕ) (t : Tape w) : Bool :=
  ((List.range w).any fun i => decide (digit t i ≠ 0)) &&
  ((List.range (k+1)).all fun j => decide (moment t j = 0))

theorem nonzero (t : Tape w) : decode t ≠ 0 ↔ ∃ i < w, digit t i ≠ 0 := by
  constructor
  · intro ne
    by_contra! h
    apply ne
    ext i
    rw [decoded,coeff_zero]
    by_cases hi : i < w
    · exact h i hi
    · rw [digit,dif_neg hi]
  · rintro ⟨i,_,nz⟩ eq
    exact nz (by rw [← decoded,eq,coeff_zero])

theorem check_exact (k : ℕ) (t : Tape w) : check k t = true ↔ Relation (decode t) (k+1) := by
  have div : (X-1:ℤ[X])^(k+1) ∣ decode t ↔ ∀ j < k+1, moment t j = 0 :=
    Demo.Tracks.binomial_iff w (k+1) (digit t)
  simp only [check,Bool.and_eq_true,List.any_eq_true,List.all_eq_true,List.mem_range,
    decide_eq_true_eq,← nonzero,← div]
  exact ⟨fun h => ⟨h.1,fun i => by rw [decoded]; exact alphabet _ _,h.2⟩,fun h => ⟨h.live,h.order⟩⟩

theorem advice_tape (hk : 0 < k) : ∃ t : Tape (advice k), check k t = true := by
  obtain ⟨P,p,hp⟩ := collision_bins (advice_room hk)
  have size : 0 < advice k := by unfold advice; have := digits_pos k; positivity
  refine ⟨encode _ P,(check_exact _ _).mpr ?_⟩
  rwa [recover p (by omega : P.natDegree + 1 ≤ advice k)]

end Advice

end
end LocalXII
