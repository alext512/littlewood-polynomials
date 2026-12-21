import Arithmetic.GridColumns

/-! The enlarged list adds exactly the constant waves in (16).
The lower cutoff is weak, the upper cutoff is strict. -/
namespace Arithmetic.Grid
open Finset Polynomial
open scoped Classical
noncomputable section

variable {m n k d : ℕ} {s : Finset ℕ} {a : ℝ}

abbrev NewRoot (m k : ℕ) (s : Finset ℕ) :=
  Σ d : ↥(extra m k \ s), ↥(primitiveRoots d.val ℂ)

abbrev Enlarged (m k : ℕ) (s : Finset ℕ) :=
  Wave m k (k+1) s ⊕ NewRoot m k s

def enlarged (t : Enlarged m k s) : ℕ → ℂ :=
  Sum.elim (fun v => waves v) (fun z j => z.2.val^j) t

theorem new_orders (hm : 2 ≤ m) (ha : Allowed m a) :
    d ∈ extra m k \ retained m k a ↔ IsPrimePow d ∧
      eps m * scale m / 4 ≤ score k d ∧ score k d < a * scale m := by
  rw [mem_sdiff,mem_extra hm,mem_retained (by omega) ((eps_pos hm).trans_le ha.1),width]
  constructor
  · rintro ⟨⟨hp,hl⟩,ht⟩
    exact ⟨hp,hl,lt_of_not_ge fun h => ht ⟨hp,h⟩⟩
  · rintro ⟨hp,hl,ht⟩
    exact ⟨⟨hp,hl⟩,fun h => (not_le.mpr ht) h.2⟩

theorem new_depth (hs : Roster m k s) (hd : d ∈ extra m k \ s) :
    depth m k (k+1) d = 1 := by
  obtain ⟨h,hh⟩ := mem_sdiff.mp hd
  have hp := powers_primePow h
  have hx : mult m k d = 0 := Nat.eq_zero_of_not_pos fun e => hh (hs.required d hp e)
  rw [depth,if_neg hp.ne_one,hx]

theorem enlarged_dvd (hs : Roster m k s) (n : ℕ) (w : ℕ → ℂ) :
    (strongPoly m k).map toC ∣ wordPoly ℂ n w ↔
      ∀ t : Enlarged m k s, dot n w (enlarged t) = 0 := by
  have ht := hs.move hs.sub (Subset.refl _)
  rw [strongPoly,← product_top ht,wave_dvd ht]
  constructor
  · intro hx t
    cases t with
    | inl v =>
      have he : v.1.val ∈ insert 1 (extra m k) :=
        (Finset.insert_subset_insert 1 hs.sub) v.1.property
      exact hx ⟨⟨v.1,he⟩,v.2⟩
    | inr z =>
      have hz := z.1.property
      let i : Fin (depth m k (k+1) z.1.val) := ⟨0,by rw [new_depth hs hz]; decide⟩
      have hh := hx ⟨⟨z.1,mem_insert_of_mem (mem_sdiff.mp hz).1⟩,i,z.2⟩
      simpa only [dot,enlarged,Sum.elim_inr,waves,i,pow_zero,one_mul] using hh
  · intro hx t
    by_cases h : t.1.val ∈ insert 1 s
    · exact hx (.inl ⟨⟨t.1,h⟩,t.2⟩)
    have hz : t.1.val ∈ extra m k \ s := mem_sdiff.mpr
      ⟨(mem_insert.mp t.1.property).resolve_left (fun e => h (mem_insert.mpr (.inl e))),
        fun e => h (mem_insert_of_mem e)⟩
    have hc : t.2.1.val = 0 :=
      Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (t.2.1.isLt.trans_le (new_depth hs hz).le))
    have hh := hx (.inr ⟨⟨t.1,hz⟩,t.2.2⟩)
    simpa only [dot,enlarged,Sum.elim_inr,waves,hc,pow_zero,one_mul] using hh

theorem enlarged_recurs (hs : Roster m k s) (u : ℕ → ℝ) :
    Recurs n ((strongPoly m k).map toReal) u ↔
      InSpan n (fun t : Enlarged m k s => enlarged t) (fun j => (u j:ℂ)) := by
  rw [← recurs_map rC,rC_toReal]
  exact recurs_span (enlarged_dvd hs n)

end
end Arithmetic.Grid
