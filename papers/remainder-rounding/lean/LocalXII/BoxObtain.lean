import LocalXII.BoxDecode

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Full
open SignReserve Schedule Compression Cost
open scoped Classical
variable {n d D k i a b u v j r : ℕ} {m : ℕ → ℕ} {P G T L : ℤ[X]} {H : ℕ → ℤ}
  {W : ℕ → ℝ} {mode : Option ℤ} {δ : ℝ} {x : Fin n → ℝ} {σ : ℤ}

theorem scale_short {E : Fin n → ℝ} (f : Form a b u δ) (le : j ≤ r)
    (sm : SignReserve.Short j E) :
    SignReserve.Short (r+u) (expandPoint a b E) := by
  obtain ⟨z,nz,bd,rp⟩ := sm
  have nb : (b:ℤ) ≠ 0 := by exact_mod_cast f.pos.ne'
  have mult (x : ℤ) (y : ℕ) (hx : |x| ≤ 2^j) (hy : y ≤ 2^u) :
      |x*(y:ℤ)| ≤ 2^(r+u) := by
    rw [abs_mul,Int.abs_natCast,pow_add]
    exact mul_le_mul (hx.trans (pow_le_pow_right₀ (by decide) le))
      (by exact_mod_cast hy) (Int.natCast_nonneg _) (by positivity)
  refine ⟨z*(b:ℤ),mul_ne_zero nz nb,mult z b bd f.den,?_⟩
  intro i
  rw [expandPoint]
  split
  next h =>
    obtain ⟨x,bd,e⟩ := rp ⟨i,h⟩
    refine ⟨x*(a:ℤ),mult x a bd f.num,?_⟩
    rw [Int.cast_mul,Int.cast_natCast,Int.cast_mul,Int.cast_natCast,e]
    have b0 : (b:ℝ) ≠ 0 := by exact_mod_cast f.pos.ne'
    field_simp
    ring
  · exact ⟨0,by rw [abs_zero]; positivity,by simp⟩

theorem valid (sl : Slack P n H W mode δ) : Input.Valid n mode := by
  rintro σ rfl
  exact ⟨sl.symmetry.1,sl.symmetry.2.1⟩

theorem obtain_slack {Q : Query} {F : DetZ} (q : ExactQuery Q) (cd : ExactDet F)
    (c : Circle D P) (f : Form a b u δ)
    (sl : Slack P n H W mode δ) (h : Bits u (pack n H %ₘ P)) :
    let T := pack n H %ₘ P
    let V := fill Q F P T mode n a b
    Budget Q univ (matrix P mode a) (rhs n P T b) (List.finRange n) n (D+n) (lpBits D n u) ∧
    Slack P n H V mode δ ∧
    SignReserve.Short (vectorBits D n u) V := by
  have fe := fits sl c.monic f.pos f.frac
  have all : ∀ i, i ∈ List.finRange n := fun i => by simp
  unfold band at fe
  obtain ⟨good,_,small⟩ := solve_spec q cd all ⟨_,fe⟩
  refine ⟨box_budget c f (valid sl) h Q,actual_slack sl c.monic f.pos f.frac good,?_⟩
  have sm := small _ (matrix_bits c f (valid sl)) (rhs_bits f h n D P)
  rw [Fintype.card_fin,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at sm
  exact scale_short f (pointBits_mono le_rfl (Nat.add_le_add_right c.size _) _) sm

end Full

end
end LocalXII
