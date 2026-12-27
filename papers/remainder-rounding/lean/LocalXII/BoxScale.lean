import LocalXII.BoxEquations

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Full
open SignReserve Schedule Compression Cost
open scoped Classical
variable {n d D k i a b u v j r : ℕ} {m : ℕ → ℕ} {P G T L : ℤ[X]} {H : ℕ → ℤ}
  {W : ℕ → ℝ} {mode : Option ℤ} {δ : ℝ} {x : Fin n → ℝ} {σ : ℤ}

def band (n : ℕ) (a b : ℕ) (P T : ℤ[X]) (mode : Option ℤ) (x : Fin n → ℝ) :=
  Mixed univ (matrix P mode a) (rhs n P T b) x

def expandPoint (a b : ℕ) (x : Fin n → ℝ) (i : ℕ) : ℝ :=
  if hi : i < n then ((a:ℝ)/b)*x ⟨i,hi⟩ else 0

@[simp] theorem at_point (i : Fin n) : expandPoint a b x i = ((a:ℝ)/b)*x i :=
  dif_pos i.isLt

theorem band_iff (hp : P.Monic) (pb : 0 < b) :
    band n a b P (pack n H %ₘ P) mode x ↔
      (∀ i, |x i| ≤ 1) ∧ mirrors mode x ∧
      Agree P (pack n H) (pack n (expandPoint a b x)) := by
  have n0 : (b:ℝ) ≠ 0 := by positivity
  have test (j : Fin P.natDegree) :
      productRow (matrix P mode a) x (Sum.inl j) = (rhs n P (pack n H %ₘ P) b (.inl j) : ℝ) ↔
        (∑ i : Fin n, expandPoint a b x i * (column P i j:ℝ)) =
          ((pack n H %ₘ P).coeff j.val:ℝ) := by
    simp only [row_left,rhs,Int.cast_mul,Int.cast_natCast,at_point,mul_assoc,← Finset.mul_sum]
    rw [div_mul_eq_mul_div,div_eq_iff n0,mul_comm _ (b:ℝ)]
  rw [band,Mixed,full_rows hp,← wall_iff (P:=P) (a:=a)]
  simp only [Within,mem_univ,forall_const]
  refine and_congr_right fun _ => ?_
  constructor
  · intro rows
    exact ⟨fun i => by simpa [rhs] using rows (Sum.inr i),
      fun j => (test j).mp (rows (.inl j))⟩
  · rintro ⟨w,q⟩ (j|i)
    · exact (test j).mpr (q j)
    · simpa [rhs] using w i

def squeeze (a b n : ℕ) (W : ℕ → ℝ) (i : Fin n) : ℝ := W i / ((a:ℝ)/b)

theorem fits (sl : Slack P n H W mode δ) (hp : P.Monic) (pb : 0 < b)
    (fr : (a:ℝ)/b = 1-δ) :
    band n a b P (pack n H %ₘ P) mode (squeeze a b n W) := by
  rw [band_iff hp pb]
  have pos : 0 ≤ (a:ℝ)/b := by positivity
  refine ⟨?_,?_,?_⟩
  · intro i
    rw [squeeze,abs_div,abs_of_nonneg pos]
    rcases pos.eq_or_lt with e|h
    · simp [← e]
    · exact (div_le_one h).mpr ((sl.cap _ i.isLt).trans_eq fr.symm)
  · intro σ hm i
    cases hm
    have q := sl.symmetry.2.2.2 i i.isLt
    rw [squeeze,squeeze,Fin.val_rev,show n - (i.val+1) = n - 1 - i.val by omega,q,mul_div_assoc]
  · have eq : pack n (expandPoint a b (squeeze a b n W)) = pack n W := by
      unfold pack
      apply sum_congr rfl
      intro i hi
      have lo := mem_range.mp hi
      rw [expandPoint,dif_pos lo,squeeze]
      change C ((a / (b:ℝ)) * (W i / (a / (b:ℝ)))) * _ = _
      rcases pos.eq_or_lt with e|h
      · have z := abs_nonpos_iff.mp ((sl.cap i lo).trans_eq (fr.symm.trans e.symm))
        simp [z]
      · rw [mul_div_cancel₀ _ h.ne']
    rw [eq]
    exact sl.align

theorem actual_slack (sl : Slack P n H W mode δ) (hp : P.Monic) (pb : 0 < b)
    (fr : (a:ℝ)/b = 1-δ) (h : band n a b P (pack n H %ₘ P) mode x) :
    Slack P n H (expandPoint a b x) mode δ := by
  obtain ⟨ok,sym,ag⟩ := (band_iff hp pb).mp h
  refine ⟨sl.pos,sl.upper,sl.odd,ag,fun i hi => ?_,?_⟩
  · rw [expandPoint,dif_pos hi,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (a:ℝ)/b)]
    exact (mul_le_of_le_one_right (by positivity) (ok _)).trans_eq fr
  · cases mode with
    | none => exact trivial
    | some σ =>
      refine ⟨sl.symmetry.1,sl.symmetry.2.1,sl.symmetry.2.2.1,fun i hi => ?_⟩
      have e := sym σ rfl ⟨i,hi⟩
      have l : n-1-i < n := by omega
      have rev : (⟨i,hi⟩:Fin n).rev = ⟨n-1-i,l⟩ := Fin.ext (by rw [Fin.val_rev]; simp; omega)
      rw [rev] at e
      rw [expandPoint,dif_pos l,expandPoint,dif_pos hi,e,mul_left_comm]

end Full

end
end LocalXII
