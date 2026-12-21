import Arithmetic.RunGap

/-! Correctness and simultaneous density for the executable decision rules. -/
namespace Arithmetic.Machine
open Finset Polynomial

open Paper

theorem sound :
    ∃ n₀ : ℕ, 4 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ k : ℕ, 0 < k → ∀ r : Bool,
      (answer n k r = some false → ¬Request n k r ∧ ¬ExactRequest n k r) ∧
      (answer n k r = some true → Request n k r ∧ ExactRequest n k r ∧
        ∃ g, Accepts (ell n) n k r (eps (ell n)) (1-margin (ell n) (eps (ell n))) g ∧
          Count (ell n) n k r (eps (ell n)) g) := by
  obtain ⟨m₀,hm₀,h⟩ := Paper.one
  refine ⟨block m₀,block_mono hm₀,?_⟩
  intro n hn k hk r
  have hn' := (block_pos _).trans_le hn
  have hm : m₀ ≤ ell n := Nat.le_log_of_pow_le (by decide) hn
  have hl := hm₀.trans hm
  have hb := block_log hn'
  obtain ⟨h₁,h₂,h₃⟩ := h _ hm n hb.1 hb.2 k hk r _ le_rfl (allowed_eps hl).2
  have ha : ExactRequest n k r → Request n k r := by
    rintro ⟨P,hP,hk',hr⟩
    exact ⟨P,hP,hk'.ge,hr⟩
  constructor
  · intro hn
    have hu := (no_iff hl hb hk).mp hn
    have hq : ¬ Request n k r := fun h => hu ((box_classes hl hb).mpr (h₁ h))
    exact ⟨hq,fun h => hq (ha h)⟩
  intro hy
  have he := (box_classes hl hb).mp ((yes_iff hl hb hk).mp hy)
  have he' := h₂ he
  obtain ⟨g,hg⟩ := he
  exact ⟨ha he',he',g,hg,h₃ g hg⟩

theorem simultaneous :
    ∃ n₀ : ℕ, 4 ≤ n₀ ∧ ∀ n ≥ n₀, flagged n = false →
      ∀ k : ℕ, 0 < k → ∀ r : Bool,
        (answer n k r = some true ↔ Request n k r) ∧
        (answer n k r = some true ↔ ExactRequest n k r) ∧
        (answer n k r = some false ↔ ¬Request n k r) := by
  obtain ⟨n₀,h₀,ht⟩ := sound
  refine ⟨n₀,h₀,?_⟩
  intro n hn h k hk r
  have he : answer n k r ≠ none := fun h' => by
    have := (flagged_exact (h₀.trans hn)).mpr ⟨k,hk,r,h'⟩
    rw [h] at this
    contradiction
  obtain ⟨ho,hi⟩ := ht n hn k hk r
  cases ha : answer n k r with
  | none => exact (he ha).elim
  | some b =>
    cases b
    · simp [(ho ha).1,(ho ha).2]
    · simp [(hi ha).1,(hi ha).2.1]

def flaggedBlock (m : ℕ) := (Ico (2^m) (2*2^m)).filter (fun n => flagged n = true)

def flaggedThrough (y : ℕ) := (Icc 4 y).filter (fun n => flagged n = true)

theorem flaggedBlock_eq {m : ℕ} (hm : 2 ≤ m) : flaggedBlock m = exceptional m := by
  classical
  exact filter_congr fun _ hi => flagged_iff hm (mem_Ico.mp hi)

theorem flaggedThrough_eq (y : ℝ) : flaggedThrough ⌊y⌋₊ = cumulative y := by
  classical
  apply filter_congr
  intro n hn
  have hl := (mem_Icc.mp hn).1
  have hm : 2 ≤ ell n := Nat.le_log_of_pow_le (by decide) hl
  exact flagged_iff hm (block_log (by omega))

theorem flagged_count (η : ℝ) (hη : 0 < η) :
    (∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∀ m ≥ m₀,
      ((flaggedBlock m).card:ℝ) ≤ ((2^m:ℕ):ℝ)^(1/8+η)) ∧
    (∃ y₀ : ℝ, 4 ≤ y₀ ∧ ∀ y ≥ y₀,
      ((flaggedThrough ⌊y⌋₊).card:ℝ) ≤ y^(1/8+η)) := by
  obtain ⟨⟨m₀,hm,hb⟩,⟨y₀,hy,hc⟩⟩ := Paper.two η hη
  refine ⟨⟨m₀,hm,?_⟩,⟨y₀,hy,?_⟩⟩
  · intro m h
    rw [flaggedBlock_eq (hm.trans h)]
    exact hb m h
  · intro y h
    rw [flaggedThrough_eq]
    exact (hc y h).1

end Arithmetic.Machine
