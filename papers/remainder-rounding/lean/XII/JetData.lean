import XII.DataRows

/-! The first changed Taylor degree at each conjugate, with both finite size bounds. -/
namespace XII
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

variable {P Q n k L r d t Z j : ℕ} {m : ℕ → ℕ} {H G V U : ℤ[X]} {z : ℂ} {τ : ℝ}

theorem int_jet_congr (hd : 0 < d) (hz : IsPrimitiveRoot z d)
    {a : ℕ} (he : cyclotomic d ℤ ^ a ∣ H-G) (hj : j < a) :
    aeval z (hasseDeriv j H) = aeval z (hasseDeriv j G) := by
  have hh := jet_zero hd hz he hj
  rwa [map_sub,map_sub,sub_eq_zero] at hh

theorem Changed.lower_Q (c : Changed n k Q r m G H V U)
    (h : Tuned P Q r n k L t Z τ) (hd : Deletion P Q n k m)
    (g : FullData P Q n k L t Z τ G) : cyclotomic Q ℤ^r ∣ H := by
  have hh := (short_main _ _ _ _).trans (c.lower h.toBalanced hd)
  have he := (pow_dvd_pow _ (show r ≤ r+2 by omega)).trans (g.at_Q h)
  simpa only [sub_add_cancel] using dvd_add hh he

theorem Changed.jet (c : Changed n k Q r m G H V U)
    (h : Tuned P Q r n k L t Z τ) (hd : Deletion P Q n k m)
    (g : FullData P Q n k L t Z τ G)
    (hz : IsPrimitiveRoot z Q) (hj : j < r+2) :
    aeval z (hasseDeriv j H) = 2 * aeval z (hasseDeriv j (alter (4*k) m Q r V U)) := by
  have he := c.agree
  rw [hd.split h.toBalanced] at he
  rw [int_jet_congr h.right.pos hz ((short_main _ _ _ _).trans he) hj,two_mul,map_add,map_add,
    _root_.map_add,_root_.map_add,jet_zero h.right.pos hz (g.at_Q h) hj,zero_add,two_mul]

theorem Changed.first (c : Changed n k Q r m G H V U)
    (h : Tuned P Q r n k L t Z τ) (hd : Deletion P Q n k m)
    (g : FullData P Q n k L t Z τ G) (hz : IsPrimitiveRoot z Q) :
    aeval z (hasseDeriv r H) ≠ 0 := by
  rw [c.jet h hd g hz (by omega)]
  exact mul_ne_zero (by norm_num) (c.move.change _ hz)

theorem Changed.jet_bounds (c : Changed n k Q r m G H V U)
    (h : Tuned P Q r n k L t Z τ) (hd : Deletion P Q n k m)
    (g : FullData P Q n k L t Z τ G) (hz : IsPrimitiveRoot z Q) :
    ‖aeval z (hasseDeriv r H)‖ ≤ 2*firstBill (4*k) m Q r ∧
    ‖aeval z (hasseDeriv (r+1) H)‖ ≤ 2*nextBill (4*k) m Q r := by
  rw [c.jet h hd g hz (by omega),c.jet h hd g hz (by omega),norm_mul,norm_mul,Complex.norm_ofNat]
  exact ⟨mul_le_mul_of_nonneg_left (c.move.first _ hz) (by norm_num),
    mul_le_mul_of_nonneg_left (c.move.next _ hz) (by norm_num)⟩

theorem Changed.different (c : Changed n k Q r m G H V U)
    (h : Tuned P Q r n k L t Z τ) (hd : Deletion P Q n k m)
    (g : FullData P Q n k L t Z τ G) :
    ¬ shortened k Q (r+1) m ∣ H-G := by
  intro he
  let z := Complex.exp (2 * Real.pi * Complex.I / Q)
  have hz : IsPrimitiveRoot z Q := Complex.isPrimitiveRoot_exp _ h.right.ne_zero
  apply c.first h hd g hz
  rw [int_jet_congr h.right.pos hz ((short_main _ _ _ _).trans he) (Nat.lt_succ_self _),
    jet_zero h.right.pos hz (g.at_Q h) (by omega)]

end
end XII
