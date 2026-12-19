import Symmetry.Shift
import Mathlib.Data.Nat.ModEq

/-! A bounded sequence of biases by averaging over strides coprime to 29.
Each step adds at most 28L to the length. It preserves mass and removes one
degree of a polynomial on each L-progression from every nonconstant mode. -/

namespace Symmetry
open Finset
noncomputable section
namespace Box

theorem stride {d : ℕ} {u : Seq ℝ} (h : ∀ i, u (i+d) = u i) (i r : ℕ) :
    u (i+r*d) = u i := by
  induction r with
  | zero => simp
  | succ r ih => rw [Nat.succ_mul, ← Nat.add_assoc, h, ih]

theorem cycle {L : ℕ} (hp : L.Coprime 29) {v : Seq ℝ}
    (hv : ∀ i, v (i+29) = v i) (i : ℕ) :
    ∑ r ∈ range 29, v (i+r*L) = ∑ r ∈ range 29, v r := by
  let e (r : ℕ) := (i+r*L)%29
  have inj : Set.InjOn e ↑(range 29) := by
    intro x hx y hy he
    have H : i+x*L ≡ i+y*L [MOD 29] := he
    exact ((Nat.ModEq.add_left_cancel (Nat.ModEq.refl i) H).cancel_right_of_coprime hp.symm).eq_of_lt_of_lt
      (mem_range.mp hx) (mem_range.mp hy)
  have he : (range 29).image e = range 29 := by
    apply eq_of_subset_of_card_le
    · intro t ht
      obtain ⟨r, _, rfl⟩ := mem_image.mp ht
      exact mem_range.mpr (Nat.mod_lt _ (by decide))
    · rw [card_image_of_injOn inj]
  have hmod (j : ℕ) : v j = v (j%29) := by
    have H := stride hv (j%29) (j/29)
    rw [Nat.mul_comm (j/29), Nat.mod_add_div] at H
    exact H
  calc
    _ = ∑ r ∈ range 29, v (e r) := sum_congr rfl fun r _ => hmod _
    _ = ∑ t ∈ (range 29).image e, v t :=
      (sum_image (fun _ hx _ hy H => inj hx hy H)).symm
    _ = _ := by rw [he]

def pad (m a : ℕ) (p : Seq ℝ) (j : ℕ) : ℝ :=
  if a ≤ j ∧ j-a < m then p (j-a) else 0

theorem pad_sum {m n a : ℕ} (h : m+a ≤ n) (p f : Seq ℝ) :
    ∑ j ∈ range n, pad m a p j * f j = ∑ i ∈ range m, p i * f (i+a) := by
  symm
  apply sum_of_injOn (fun i => i+a)
  · intro i _ j _ e
    exact Nat.add_right_cancel e
  · intro i hi
    have := mem_range.mp hi
    exact mem_range.mpr (show i+a < n by omega)
  · intro j _ hj
    have hk : ¬(a ≤ j ∧ j-a < m) := by
      intro hk
      exact hj ⟨j-a, mem_range.mpr hk.2, Nat.sub_add_cancel hk.1⟩
    simp [pad, hk]
  · intro i hi
    simp [pad, mem_range.mp hi]

def step (m L : ℕ) (p : Seq ℝ) (j : ℕ) : ℝ :=
  (1/29:ℝ) * ∑ r ∈ range 29, pad m (r*L) p j

theorem step_sum {m n L : ℕ} (h : m+28*L ≤ n) (p f : Seq ℝ) :
    ∑ j ∈ range n, step m L p j * f j =
      (1/29:ℝ) * ∑ r ∈ range 29, ∑ i ∈ range m, p i * f (i+r*L) := by
  simp only [step, mul_assoc, sum_mul, ← mul_sum]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun r hr => pad_sum ?_ p f
  have hr' : r ≤ 28 := Nat.le_of_lt_succ (mem_range.mp hr)
  exact (Nat.add_le_add_left (Nat.mul_le_mul_right L hr') m).trans h

theorem step_bound {p : Seq ℝ} (hb : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (m L j : ℕ) :
    0 ≤ step m L p j ∧ step m L p j ≤ 1 := by
  have H (r : ℕ) : 0 ≤ pad m (r*L) p j ∧ pad m (r*L) p j ≤ 1 := by
    unfold pad
    split
    · exact hb _
    · exact ⟨le_rfl, zero_le_one⟩
  constructor
  · exact mul_nonneg (by norm_num) (sum_nonneg fun r _ => (H r).1)
  · have hh := sum_le_sum (s := range 29) (fun r _ => (H r).2)
    norm_num at hh
    unfold step
    linarith

theorem lower {L k : ℕ} {u : Seq ℝ} (h : act (delta L ^ (k+1)) u = 0)
    (r : ℕ) : act (delta L ^ k) ((fun i => u (i+r*L)) - u) = 0 := by
  rw [act_pow] at h
  have he (i : ℕ) : act (delta L ^ k) u (i+L) = act (delta L ^ k) u i := by
    apply sub_eq_zero.mp
    rw [← act_delta, h]
    rfl
  rw [act_minus, sub_eq_zero]
  funext i
  rw [act_shift]
  exact stride he i r

theorem step_period {m n L : ℕ} (h : m+28*L ≤ n) (hp : L.Coprime 29)
    (p : Seq ℝ) {v : Seq ℝ} (hv : ∀ i, v (i+29) = v i) :
    ∑ j ∈ range n, step m L p j * v j =
      (1/29:ℝ) * ((∑ i ∈ range m, p i) * ∑ r ∈ range 29, v r) := by
  rw [step_sum h, sum_comm, sum_mul]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sum, cycle hp hv i]

def Kills (m L k : ℕ) (p : Seq ℝ) : Prop :=
  ∀ z : Seq ℝ, (∀ i, z (i+29) = z i) → (∑ i ∈ range 29, z i) = 0 →
    ∀ u : Seq ℝ, act (delta L ^ k) u = 0 → ∑ i ∈ range m, p i * z i * u i = 0

/-- Subtracting a translate reduces the order by one. The term left over
after this subtraction cancels by summation over a full set of residues. -/
theorem step_kills {m n L k : ℕ} (h : m+28*L ≤ n) (hp : L.Coprime 29)
    {p : Seq ℝ} (H : Kills m L k p) : Kills n L (k+1) (step m L p) := by
  intro z hz h0 u hu
  have shift (r : ℕ) :
      ∑ i ∈ range m, p i * (z (i+r*L) * u (i+r*L)) =
        ∑ i ∈ range m, p i * u i * z (i+r*L) := by
    have hz' (i : ℕ) : z (i+29+r*L) = z (i+r*L) := by
      rw [show i+29+r*L = i+r*L+29 by omega, hz]
    have h0' : ∑ i ∈ range 29, z (i+r*L) = 0 := by
      rw [← h0, ← cycle (Nat.coprime_one_left 29) hz (r*L)]
      exact sum_congr rfl fun i _ => by rw [Nat.mul_one, Nat.add_comm]
    have hdiff := H (fun i => z (i+r*L)) hz' h0' _ (lower hu r)
    rw [← sub_eq_zero, ← sum_sub_distrib]
    refine Eq.trans (sum_congr rfl ?_) hdiff
    intro i _
    simp only [Pi.sub_apply]
    ring
  simp only [mul_assoc]
  rw [step_sum h p (fun j => z j * u j)]
  simp_rw [shift]
  rw [sum_comm]
  simp_rw [← mul_sum, cycle hp hz, h0, mul_zero, sum_const_zero, mul_zero]

theorem make {b n L k : ℕ} (hn : 0 < n) (hb : 0 < b) (hp : L.Coprime 29)
    (hw : b+k*(28*L) ≤ n) :
    ∃ p : Seq ℝ, (∀ j, 0 ≤ p j ∧ p j ≤ 1) ∧ (∑ j ∈ range n, p j) = (b:ℝ) ∧
      Kills n L k p ∧ (0 < k → ∀ v : Seq ℝ, (∀ i, v (i+29) = v i) →
        ∑ j ∈ range n, p j * v j = (1/29:ℝ) * (b * ∑ r ∈ range 29, v r)) := by
  induction k generalizing n with
  | zero =>
    simp only [Nat.zero_mul, Nat.add_zero] at hw
    have hn : (0:ℝ) < n := by exact_mod_cast hn
    refine ⟨fun _ => (b:ℝ)/n, fun _ => ⟨by positivity, ?_⟩, ?_, ?_, by omega⟩
    · exact (div_le_one hn).mpr (by exact_mod_cast hw)
    · rw [sum_const, card_range, nsmul_eq_mul, mul_div_cancel₀ _ hn.ne']
    · intro z _ _ u hu
      simp only [pow_zero, act_one] at hu
      simp [hu]
  | succ k ih =>
    let m := b + k*(28*L)
    have h : m+28*L ≤ n := by
      rw [Nat.succ_mul, ← Nat.add_assoc] at hw
      exact hw
    obtain ⟨p,hp',hm,he,_⟩ := ih (n := m) (Nat.add_pos_left hb _) le_rfl
    refine ⟨step m L p, step_bound hp' m L, ?_, step_kills h hp he, ?_⟩
    · have ha := step_period h hp p (v := fun _ => 1) (fun _ => rfl)
      rw [hm] at ha
      norm_num at ha
      linarith
    · intro _ v hv
      rw [step_period h hp p hv, hm]

end Box

/-- Bounded biases with the given residue totals and zero pairing against
every sequence annihilated by the kth difference at stride L. -/
theorem box_means {n b k L s : ℕ} (hn : 0 < n) (hb : 0 < b) (hk : 0 < k)
    (hL : 0 < L) (hp : L.Coprime 29) (hw : b+k*(29*L-1) ≤ n)
    (hsize : 4*29^(s+1) ≤ 3*b)
    (z : ℕ → ℤ) (hz : ∀ i < 29, |z i| ≤ 1) (h0 : ∑ i ∈ range 29, z i = 0) :
    ∃ w : ℕ → ℝ, (∀ j, |w j| ≤ 3/4) ∧
      (∀ u : ℕ → ℝ, act (delta L ^ k) u = 0 → ∑ j ∈ range n, w j*u j = 0) ∧
      (∀ u : ℕ → ℝ, (∀ j, u (j+29) = u j) →
        ∑ j ∈ range n, w j*u j = (29:ℝ)^s * ∑ i ∈ range 29, (z i : ℝ)*u i) := by
  have hw' : b+k*(28*L) ≤ n := by
    exact (Nat.add_le_add_left (Nat.mul_le_mul_left k (show 28*L ≤ 29*L-1 by omega)) b).trans hw
  obtain ⟨p,hp',_,he,ha⟩ := Box.make hn hb hp hw'
  let a (j : ℕ) : ℝ := z (j%29)
  have ap (j : ℕ) : a (j+29) = a j := by simp [a]
  have base (i : ℕ) (hi : i ∈ range 29) : a i = (z i:ℝ) := by
    simp [a, Nat.mod_eq_of_lt (mem_range.mp hi)]
  have a0 : ∑ i ∈ range 29, a i = 0 := by
    rw [sum_congr rfl base, ← Int.cast_sum, h0, Int.cast_zero]
  let c := (29:ℝ)^(s+1) / b
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have hc : 0 ≤ c := by unfold c; positivity
  have hc' : c ≤ 3/4 := by
    have H : (4:ℝ)*29^(s+1) ≤ 3*b := by exact_mod_cast hsize
    exact (div_le_iff₀ hb').mpr (by linarith)
  refine ⟨fun j => c * (p j * a j), ?_, ?_, ?_⟩
  · intro j
    have H : |a j| ≤ 1 := by
      unfold a
      rw [← Int.cast_abs]
      exact_mod_cast hz _ (Nat.mod_lt j (by decide : 0 < 29))
    rw [abs_mul, abs_mul, abs_of_nonneg hc, abs_of_nonneg (hp' j).1]
    exact (mul_le_of_le_one_right hc
      ((mul_le_of_le_one_right (hp' j).1 H).trans (hp' j).2)).trans hc'
  · intro u hu
    simp only [mul_assoc c, ← mul_sum, he a ap a0 u hu, mul_zero]
  · intro u hu
    have H : ∀ i, (fun j => a j*u j) (i+29) = (fun j => a j*u j) i := by
      intro i
      simp only [ap, hu]
    simp only [mul_assoc c, mul_assoc (p _), ← mul_sum]
    rw [ha hk _ H, sum_congr (s₁ := range 29) rfl
      (show ∀ i ∈ range 29, a i * u i = (z i : ℝ) * u i from
        fun i hi => by rw [base i hi])]
    unfold c
    rw [pow_succ]
    field_simp
    ring

end
end Symmetry
