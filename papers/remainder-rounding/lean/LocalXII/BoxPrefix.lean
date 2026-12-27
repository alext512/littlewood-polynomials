import LocalXII.BoxObtain

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Full
open SignReserve Schedule Compression Cost
open scoped Classical
variable {n d D k i a b u v j r : ℕ} {m : ℕ → ℕ} {P G T L : ℤ[X]} {H : ℕ → ℤ}
  {W : ℕ → ℝ} {mode : Option ℤ} {δ : ℝ} {x : Fin n → ℝ} {σ : ℤ}

def prefixCap (D n u : ℕ) := mapBits D n + vectorBits D n u

theorem prefix_short (g : Circle D G) (s : Slack P n H W mode δ)
    (x : SignReserve.Short (vectorBits D n u) W) (h : i ≤ n) :
    SignReserve.Short (prefixCap D n u) (pref G W i) := by
  obtain ⟨q,pos,le,scale⟩ := unpack x
  have sm : Height 0 (pack i W) := by
    intro j
    rw [Compression.site,pow_zero]
    split
    next hj => exact (s.cap j (hj.trans_le h)).trans (sub_le_self _ s.pos.le)
    · simp
  have sc : Scales q (pack i W) := by
    intro j
    rw [Compression.site]
    split
    · exact scale j
    · exact whole_zero _
  have low : (pack i W).natDegree ≤ n := by
    rcases i.eq_zero_or_pos with e|p
    · simp [e,pack]
    · exact (pack_width p _).le.trans h
  have a := sm.rem g low
  rw [zero_add] at a
  rw [← vector _ g.monic]
  exact written pos le (fun j => a j) (fun j => sc.rem g.monic j)

theorem input_le : u ≤ prefixCap D n u := by
  unfold prefixCap vectorBits
  omega

def oracle (P T G : ℤ[X]) (mode : Option ℤ) (n a b : ℕ) (j : ℕ) :=
  pref G (fill refQuery refDet P T mode n a b) (min j n)

theorem obtained (c : Circle D P) (g : Circle D G) (f : Form a b u δ)
    (sl : Slack P n H W mode δ) (h : Bits u (pack n H %ₘ P)) :
    let T := pack n H %ₘ P
    let V := fill refQuery refDet P T mode n a b
    Budget refQuery univ (matrix P mode a) (rhs n P T b) (List.finRange n) n (D+n) (lpBits D n u) ∧
    Slack P n H V mode δ ∧ SignReserve.Short (vectorBits D n u) V ∧
    (∀ i ≤ n, oracle P T G mode n a b i = pref G V i) ∧
    ∀ i, SignReserve.Short (prefixCap D n u) (oracle P T G mode n a b i) := by
  obtain ⟨bill,good,sm⟩ := obtain_slack refQuery_exact refDet_exact c f sl h
  exact ⟨bill,good,sm,fun _ hi => by rw [oracle,min_eq_left hi],
    fun _ => prefix_short g good sm (min_le_right _ _)⟩

end Full

end
end LocalXII
