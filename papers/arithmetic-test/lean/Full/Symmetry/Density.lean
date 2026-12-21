import Mathlib.Data.Nat.Log
import Symmetry.Conclusion

namespace Symmetry.FrequencyLower
open Finset
variable {k t Z A N d n : ℕ}

/-! Round the dyadic exponent up to a multiple of 28. The resulting
power of two is at most 2^28 times the target order. -/
theorem round_step (hk : 0 < k) (cap : k < 2^(28*t)) :
    ∃ d ≤ t, k < 2^(28*d) ∧ 2^(28*d) ≤ 2^28*k := by
  have H : ∃ d, k < 2^(28*d) := ⟨t,cap⟩
  let d := Nat.find H
  have large : k < 2^(28*d) := Nat.find_spec H
  refine ⟨d,Nat.find_min' H cap,large,?_⟩
  have pos : 0 < d := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Nat.mul_zero,pow_zero] at large
    omega
  have low : 2^(28*(d-1)) ≤ k :=
    le_of_not_gt (Nat.find_min H (show d-1 < d by omega))
  nth_rw 1 [show 28*d = 28+28*(d-1) by omega]
  rw [pow_add]
  exact Nat.mul_le_mul_left _ low

theorem block_index {X J : ℕ} (f : ℕ → ℕ)
    (low : ∀ t, 0 < t → 2^t ≤ f t)
    (jump : ∀ t, f (t+8) = f t * J)
    (start : 2*f 8 ≤ X) :
    ∃ t, 0 < t ∧ 8 ∣ t ∧ t ≤ Nat.log 2 X ∧
      2*f t ≤ X ∧ X < 2*f t * J := by
  have H : ∃ j, X < 2*f (8*(j+1)) := by
    refine ⟨X,?_⟩
    have e := (Nat.lt_two_pow_self (n := X)).trans_le
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : X ≤ 8*(X+1)))
    exact e.trans_le ((low _ (by omega)).trans (by omega))
  let j := Nat.find H
  have over : X < 2*f (8*(j+1)) := Nat.find_spec H
  have pos : 0 < j := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h] at over
    exact (not_le_of_gt over) start
  have fit : 2*f (8*j) ≤ X := by
    have e := Nat.find_min H (show j-1 < j by omega)
    rw [Nat.sub_add_cancel pos] at e
    exact le_of_not_gt e
  have p : 0 < 8*j := by omega
  rw [Nat.mul_succ,jump,← Nat.mul_assoc] at over
  exact ⟨8*j,p,dvd_mul_right _ _,
    Nat.le_log_of_pow_le (by decide) ((low _ p).trans (by omega)),fit,over⟩

theorem progression (u A N : ℕ) (p : 0 < A) (small : 1000*A < N)
    (left : 3*N < 2*u) (right : 2*u ≤ 3*N + 94*A) :
    ∃ E : Finset ℕ, N < 300*A*E.card ∧
      ∀ n ∈ E, (∃ i : ℕ, n = u + 29*A*i) ∧ 3*N < 2*n ∧ 3*n < 5*N := by
  let g (i : ℕ) := u+29*A*i
  have inj : Function.Injective g := fun x y h => Nat.eq_of_mul_eq_mul_left
    (by positivity : 0 < 29*A) (Nat.add_left_cancel h)
  refine ⟨(range (N/(300*A)+1)).image g,?_,?_⟩
  · rw [card_image_of_injective _ inj, card_range]
    exact Nat.lt_mul_div_succ N (by omega)
  · intro n hn
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
    have bound := (Nat.mul_le_mul_left (300*A)
      (Nat.le_of_lt_succ (mem_range.mp hi))).trans (Nat.mul_div_le N _)
    rw [Nat.mul_assoc] at bound
    refine ⟨⟨i,rfl⟩,?_⟩
    unfold g
    rw [Nat.mul_assoc]
    omega

/-- Every length in the short progression satisfies the hypotheses used
for the sign theorem. This uses the flexible dyadic exponent of Frame. -/
theorem valid {s L : ℕ} (base : Base L)
    (p : 0 < t) (ht : 8 ∣ t) (es : s = 135488*t) (ek : k = 28*s+4)
    (ez : Z = enlarge L) (ea : A = spacing d Z) (en : N = mass s)
    (pow : k < 2^(28*d)) (small : 1000*A < N)
    (site : ∃ i : ℕ, n = selectN A N + 29*A*i) (lo : 3*N < 2*n) (hi : 3*n < 5*N) :
    Frame t s k L Z n := by
  have pos : 0 < A := by
    rw [ea,spacing,ez]
    exact Nat.mul_pos base.nonzero (by positivity)
  have setup : Setup t s k L Z n := by
    refine ⟨p,ht,es,ek,base.pos,base.size.trans (n_two_le (Nat.le_mul_of_pos_right _ p)),
      base.cop,base.periods,ez.symm ▸ Base.divides _,ez.symm ▸ Base.all_steps _,?_,?_⟩
    · have low := mass_lower p es
      rw [← en] at low
      omega
    · have top := mass_upper p es
      rw [← en] at top
      omega
  have zm : Z % 29 = 1 := ez.symm ▸ base.residue
  have am : A % 29 = 1 := by rw [ea]; exact spacing_mod d zm
  obtain ⟨i,eq⟩ := site
  have u : k*(29*Z-1) ≤ 29*A := by
    refine (Nat.mul_le_mul pow.le (Nat.sub_le (29*Z) 1)).trans ?_
    rw [ea,spacing]
    exact le_of_eq (by ring)
  refine ⟨setup,zm,?_,en ▸ lo.le,en ▸ hi,⟨28*d,?_,pow⟩,?_⟩
  · have h := select_mod am N
    rw [eq,Nat.mul_assoc]
    omega
  · change spacing d Z ∣ n
    rw [← ea,eq,selectN]
    exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  · have R := (select_zone pos small).2.2.2
    rw [← en]
    omega

def scale (t : ℕ) := mass (135488*t)
def cost (Z : ℕ) := 300 * (Z * (2^28 * 2^22))

theorem block (p : 0 < t) (ht : 8 ∣ t) {s L : ℕ} (base : Base L)
    (es : s = 135488*t) (ek : k = 28*s+4) (ez : Z = enlarge L) (en : N = mass s) :
    ∃ E : Finset ℕ, N ≤ cost Z*t*E.card ∧
      ∀ n ∈ E, n ≤ 2*N ∧ Frame t s k L Z n := by
  have setup := (chosen_frame base p ht es ek ez rfl).toSetup
  have cap := setup.k_size.trans (n_two_le (by omega : 23*t ≤ 28*t))
  obtain ⟨d,hd,pow,hi⟩ := round_step setup.k_pos (show k < 2^(28*t) by omega)
  let A := spacing d Z
  have zpos : 0 < Z := ez.symm ▸ base.nonzero
  have ap : 0 < A := Nat.mul_pos zpos (by positivity)
  have small : 1000*A < N := by
    rw [en]
    apply lt_of_le_of_lt _ (mass_margin p es (ez.symm ▸ base.generous : Z ≤ 2^133000))
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left Z (n_two_le (by omega)))
  obtain ⟨left,right⟩ := select_bounds ap N
  obtain ⟨E,card,H⟩ := progression _ _ _ ap small left right
  refine ⟨E,card.le.trans (Nat.mul_le_mul_right _ ?_),?_⟩
  · have step : k ≤ 2^22*t := by rw [setup.k_eq]; omega
    unfold cost
    rw [Nat.mul_assoc 300, Nat.mul_assoc Z, Nat.mul_assoc (2^28)]
    exact Nat.mul_le_mul_left 300 (Nat.mul_le_mul_left Z
      (hi.trans (Nat.mul_le_mul_left _ step)))
  · intro j hj
    obtain ⟨site,l,r⟩ := H j hj
    exact ⟨by omega,valid base p ht es ek ez rfl en pow small site l r⟩

theorem jump_size (d : ℕ) (hd : d = 135488*8) (t : ℕ) : scale (t+8) = scale t * 29^d := by
  unfold scale mass
  rw [← pow_add]
  exact congrArg (fun r : ℕ => 29^r)
    (show 135488*(t+8)+1 = 135488*t+1+d by omega)

theorem low_scale (t : ℕ) (p : 0 < t) : 2^t ≤ scale t :=
  (n_two_le (by omega : t ≤ 657000*t)).trans (mass_lower p rfl)

theorem final_size {J X C m : ℕ} (a : X < 2*N*J) (b : N ≤ C*t*m)
    (c : t ≤ Nat.log 2 X) : X ≤ (2*J*C) * Nat.log 2 X * m := by
  apply a.le.trans
  calc
    _ ≤ 2*(C*Nat.log 2 X*m)*J :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (b.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left C c))))
    _ = _ := by ring

/-- At least X/(C log₂ X) distinct lengths at most X support the construction.
Only cardinality, multiplication and the floor logarithm enter the statement. -/
theorem many_frames :
    ∃ C X₀ : ℕ, 0 < C ∧ ∀ X ≥ X₀, ∃ E : Finset ℕ,
      X ≤ C * Nat.log 2 X * E.card ∧
      ∀ n ∈ E, n ≤ X ∧ ∃ t s k L Z, Frame t s k L Z n := by
  obtain ⟨d,hd⟩ : ∃ d : ℕ, d = 135488*8 := ⟨_,rfl⟩
  let J := (29:ℕ)^d
  let Z := enlarge basic
  have zp : 0 < Z := basic_spec.nonzero
  have cp : 0 < cost Z := Nat.mul_pos (by decide : 0 < 300)
    (Nat.mul_pos zp (by decide : 0 < 2^28 * 2^22))
  have jp : 0 < J := Nat.pow_pos (by decide)
  refine ⟨2*J*cost Z,2*scale 8,Nat.mul_pos (Nat.mul_pos (by decide) jp) cp,?_⟩
  intro X hx
  obtain ⟨t,p,ht,le,lo,hi⟩ := block_index scale low_scale (jump_size d hd) hx
  obtain ⟨E,card,ok⟩ := block p ht basic_spec rfl rfl rfl (rfl : scale t = mass (135488*t))
  refine ⟨E,final_size hi card le,?_⟩
  intro n hn
  obtain ⟨small,frame⟩ := ok n hn
  exact ⟨small.trans lo,_,_,_,_,_,frame⟩

/-- Lower half of the order-of-magnitude estimate for exceptional lengths.
Every length counted here fails at the maximum, and all four profiles
occur exponentially often. This is a lower bound only. -/
theorem frequent_failures :
    ∃ C X₀ : ℕ, 0 < C ∧ ∀ X ≥ X₀, ∃ E : Finset ℕ,
      X ≤ C * Nat.log 2 X * E.card ∧
      ∀ n ∈ E, n ≤ X ∧ ∃ s, Failure n (28*s+4) ∧ Four n s := by
  obtain ⟨C,X₀,hc,H⟩ := many_frames
  refine ⟨C,X₀,hc,?_⟩
  intro X hx
  obtain ⟨E,card,ok⟩ := H X hx
  refine ⟨E,card,?_⟩
  intro n hn
  obtain ⟨bound,t,s,k,L,Z,h⟩ := ok n hn
  have eq := h.order
  subst k
  exact ⟨bound,s,frame_failure h,frame_profiles h⟩

end Symmetry.FrequencyLower
