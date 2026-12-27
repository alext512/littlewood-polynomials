import XII.Numerators

/-! Classify nonzero columns and prove both rates at the available conjugates, uniformly over both lists. -/
namespace XII.Frame
open Finset Filter Polynomial Arithmetic
open Arithmetic.Legendre
open scoped Classical Topology ComplexConjugate
noncomputable section

variable {P Q n k l r d t Z D j : ℕ} {m : ℕ → ℕ} {H G : ℤ[X]} {z : ℂ} {τ ε : ℝ}

/-- Orders capable of carrying a nonzero coordinate outside the reserved value. -/
def Active (P Q r l d j : ℕ) :=
  (d = Q ∧ r ≤ j ∧ j ≤ r+1) ∨
    (IsPrimePow d ∧ l < d ∧ d.minFac ≠ P.minFac ∧ j = 0)

theorem Face.bounded (f : Face Q n k r m G H) (h : Range n k) :
    Bounded (rows (4*k) m) (4*k) := by
  have hh := h.pos
  exact rows_bounded (by omega) fun d _ => (f.sub d).trans ((copies_le_raised _ _ _).trans
    ((h.max d).trans (by omega)))

theorem Face.value (f : Face Q n k r m G H)
    (h : Tuned P Q r n k l t Z τ) (g : FullData P Q n k l t Z τ G)
    (hz : IsPrimitiveRoot z t) (hj : j < m t) :
    colSum n j (H.map toC).coeff z = colSum n j (scaled P Z n k t τ) z := by
  have he := f.sub t
  rw [h.simple] at he
  have hi : j = 0 := by omega
  have ht := row_congr ((Nat.zero_le _).trans_lt hj) h.pos_t hz
    (f.match_rows t h.idx h.ne_Q)
  have hc := (cyclo_dvd_iff h.pos_t hz _).mp (g.at_t h)
  rw [_root_.map_sub,sub_eq_zero] at hc
  rw [hi,value_coord f.grade,ht,hc,← h.scaled_test hz.pow_eq_one]
  simp [colSum,testAt,wave,L,normFactor,raw]

theorem Face.start (f : Face Q n k r m G H)
    (h : Tuned P Q r n k l t Z τ) (g : FullData P Q n k l t Z τ G)
    (hd : d ∈ Icc 1 (4*k)) (he : d ≠ Q) (ht : d ≠ t)
    (hi : initialOrder P Q l d) (hz : IsPrimitiveRoot z d) (hj : j < m d) :
    colSum n j (H.map toC).coeff z = 0 := by
  have hp := (mem_Icc.mp hd).1
  apply zero_coord f.grade hp hz _ hj
  have hh := (pow_dvd_pow _ (f.sub d)).trans (g.zero h hp ht hi)
  simpa only [sub_add_cancel] using dvd_add (f.match_rows _ hd he) hh

theorem Face.high (f : Face Q n k r m G H) (p : Prices Q n k r l ε)
    (h : Tuned P Q r n k l t Z τ) (g : FullData P Q n k l t Z τ G)
    (hd : d ∈ Icc 1 (4*k)) (he : d ≠ Q) (hi : ¬initialOrder P Q l d)
    (hz : IsPrimitiveRoot z d) (hj : j < m d) :
    Active P Q r l d j ∧ ‖colSum n j (H.map toC).coeff z‖ ≤ decay n (1-ε) := by
  have hp := (mem_Icc.mp hd).1
  have hu : l < d := lt_of_not_ge (fun hx => hi (Or.inl hx))
  have ha := (Nat.zero_le _).trans_lt hj
  have hc := ha.trans_le (f.sub d)
  obtain ⟨hb,_,hm⟩ := h.high d hu hc
  have hj' : j = 0 := by have := hj.trans_le (f.sub d); omega
  have hP : d.minFac ≠ P.minFac := fun hx => hi (Or.inr ⟨hb,Or.inr (Or.inl hx)⟩)
  refine ⟨Or.inr ⟨hb,hu,hP,hj'⟩,?_⟩
  rw [hj',value_coord f.grade,row_congr ha hp hz (f.match_rows _ hd he),
    norm_div,Complex.norm_natCast]
  exact (div_le_div_of_nonneg_right (g.high h hp hc hi hz) (by positivity)).trans (p.high _ hd hu hc)

theorem Face.activity (f : Face Q n k r m G H) (p : Prices Q n k r l ε)
    (h : Tuned P Q r n k l t Z τ) (g : FullData P Q n k l t Z τ G)
    (hd : d ∈ Icc 1 (4*k)) (ht : d ≠ t)
    (hz : IsPrimitiveRoot z d) (hj : j < m d) (hc : colSum n j (H.map toC).coeff z ≠ 0) :
    Active P Q r l d j ∧ ‖colSum n j (H.map toC).coeff z‖ ≤ decay n (1/2-ε) := by
  by_cases he : d = Q
  · subst d
    have hu := hj.trans_le (f.sub Q)
    rw [h.q_copies] at hu
    have hr : r ≤ j := le_of_not_gt (fun hl =>
      hc (zero_coord f.grade h.right.pos hz f.vanishes hl))
    exact ⟨Or.inl ⟨rfl,hr,by omega⟩,f.jet p h.right.pos hz (by omega)⟩
  have hi : ¬initialOrder P Q l d := fun hx => hc (f.start h g hd he ht hx hz hj)
  obtain ⟨ha,hb⟩ := f.high p h g hd he hi hz hj
  exact ⟨ha,hb.trans (decay_anti _ (by linarith))⟩

end
end XII.Frame
