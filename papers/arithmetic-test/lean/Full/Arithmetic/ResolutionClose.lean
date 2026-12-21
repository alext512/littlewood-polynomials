import Arithmetic.SignalError

/-! Feed the actual resolution of (18) and the uniform cost conclusion
into Lemma 2 in the published coordinates. -/
namespace Arithmetic.Grid
open Polynomial Finset Filter
noncomputable section

variable {m n k : ℕ} {a : ℝ} {u B : ℕ → ℝ} {g : ℕ → ℤ}

theorem resolved_span (hm : Deep m) (hm' : 32768 ≤ m) (h : Signal m n k a u B g)
    (R : Harmonic.Resolution (ceiling m) n u B g (basePad m k a))
    (hs : ∀ d ∈ Icc 1 (ceiling m),
      basePad m k a d < Harmonic.levels R.G (basePad m k a) d →
        d ∈ extra m k ∧ Harmonic.levels R.G (basePad m k a) d ≤ mult m k d+1) :
    EnlargedSpan m n k (retained m k a) u := by
  let f := Harmonic.levels R.G (basePad m k a)
  have he (d : ℕ) (hd : d ∈ Icc 1 (ceiling m)) : f d ≤ fullPad m k d := by
    rcases le_or_gt (f d) (basePad m k a d) with ht|ht
    · exact ht.trans (padding_mono (retained_sub_extra hm.ge h.level.1) _ _ _)
    obtain ⟨hl,hu⟩ := hs d hd ht
    rw [fullPad,padding,if_neg (powers_primePow hl).ne_one,if_pos hl]
    exact hu
  have hd : layers (ceiling m) f ∣ strongPoly m k := by
    rw [← layers_strong hm.room h.bound (ceiling_five hm')]
    exact layers_dvd he
  have hg := real_kill (drive_kill (Polynomial.map_dvd toC hd) R.padded_limits.kill)
  have hg' : Recurs n ((strongPoly m k).map toReal) (Symmetry.liftZ R.G) :=
    fun i _ => congrFun hg i
  have hu := (h.row hm.toSpace.toRegular).recur.of_dvd
    (Polynomial.map_dvd toReal (base_dvd_strong k hm.ge h.level))
  apply (enlarged_span_iff (h.list hm.room) u).mpr
  exact (hu.add hg').congr fun i hi => by simp [Symmetry.liftZ,R.agrees i hi]

theorem resolved_close :
    ∀ᶠ m : ℕ in atTop, ∀ n k, InBlock m n → 0 < k → k ≤ cap m →
      ∀ a, Allowed m a → CloseGrid m n k a := by
  filter_upwards [deep_eventually,eventually_ge_atTop 32768,
    uniform_cost (by norm_num : (0:ℝ) < 1/8)] with m hm hm' hh
  intro n k hn hk0 hk a ha u B g hB hu hu' he
  have h : Signal m n k a u B g := ⟨hn,hk0,hk,ha,hB,hu,hu',he⟩
  obtain ⟨R⟩ := Harmonic.resolve hm hm' h
  refine ⟨?_,resolved_span hm hm' h R (fun d hd hl => (hh _ _ _ _ _ _ h R d hd hl).2.2.2)⟩
  intro j hj
  refine ((h.row hm.toSpace.toRegular).small hm j hj).trans (hm.spread_le.trans ?_)
  apply one_div_le_one_div_of_le (mul_pos (by norm_num) (modeCost_pos _ _ _))
  linarith [modeCost_bound hm.toSpace.toRegular (h.list hm.room),
    modeCost_pos m k (retained m k a)]

end
end Arithmetic.Grid
