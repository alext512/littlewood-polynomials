import Sw.Tone

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Symmetry

variable {d e n i : ℕ} {u v : Seq ℂ} {z : ℂ} {H : ℝ} {F : ℤ[X]}

def Bound (n : ℕ) (u : Seq ℂ) (H : ℝ) := ∀ j < n, ‖u j‖ ≤ H

theorem Bound.short (h : Bound n u H) (l : i ≤ n) : Bound i u H :=
  fun _ hj => h _ (hj.trans_le l)

theorem Bound.tone_le (h : Bound n u H) (hz : ‖z‖ = 1) (len : i+d ≤ n) :
    ‖tone z d u i‖ ≤ d*H := by
  calc
    _ ≤ ∑ j ∈ range d, ‖z⁻¹^j*u (i+j)‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ range d, H := by
      apply sum_le_sum
      intro j hj
      rw [norm_mul,norm_pow,norm_inv,hz,inv_one,one_pow,one_mul]
      exact h _ (lt_of_lt_of_le (Nat.add_lt_add_left (mem_range.mp hj) i) len)
    _ = _ := by simp

theorem Bound.tone_bound (h : Bound n u H) (hz : ‖z‖ = 1) (len : i+d ≤ n) :
    Bound i (tone z d u) (d*H) :=
  fun _ hj => h.tone_le hz (by omega)

theorem tone_drop (hd : 0 < d) (he : 0 < e) (hne : e ≠ d)
    (hz : IsPrimitiveRoot z d) (g : act (F * phi e) u = 0) :
    act F (tone z (d*e) u) = 0 := by
  rw [tone_act]
  rw [mul_comm,act_mul] at g
  apply tone_off he g (by rw [pow_mul,hz.pow_eq_one,one_pow]) (hz.ne_zero hd.ne')
    (fun h => hne (h.unique hz))
  exact fun j => (period g).mult j d

/-- Only the weighted sum of the desired periodic part matters. -/
def Filters (d : ℕ) (z : ℂ) (F : ℤ[X]) (l : ℕ) : Prop :=
  ∀ (u v : Seq ℂ) (n i : ℕ) (H : ℝ), act F u = 0 → Repeats d v →
    Bound n (u+v) H → i+d+l ≤ n → ‖tone z d v i‖ ≤ d*H

theorem trivial_filter (hz : ‖z‖ = 1) : Filters d z 1 0 := by
  intro u v n i H h _ g l
  rw [act_one] at h
  rw [h,zero_add] at g
  exact g.tone_le hz l

theorem filter_next {l : ℕ} (f : Filters d z F l) (hd : 0 < d)
    (he : 0 < e) (hne : e ≠ d) (hz : IsPrimitiveRoot z d) :
    Filters d z (F * phi e) (l + d*e) := by
  intro u v n i H h hv b len
  have iv : Repeats d (tone z (d*e) v) := by
    intro j
    simp only [tone,Nat.add_right_comm j d,hv _]
  have bb := b.tone_bound (hz.norm'_eq_one hd.ne')
    (show i+d+l + d*e ≤ n by omega)
  rw [tone_add] at bb
  have g := f _ _ _ i _ (tone_drop hd he hne hz h) iv bb le_rfl
  have nr : ‖((d*e:ℕ):ℂ)‖ = ((d*e:ℕ):ℝ) := by simp
  rw [tone_comm, (tone_eigen hz.pow_eq_one (hz.ne_zero hd.ne') hv).tone_at
    (hz.ne_zero hd.ne'),norm_mul,nr,mul_left_comm (d:ℝ)] at g
  exact le_of_mul_le_mul_left g (by positivity)

theorem filter_power {l m : ℕ} (f : Filters d z F l) (hd : 0 < d)
    (he : 0 < e) (hne : e ≠ d) (hz : IsPrimitiveRoot z d) :
    Filters d z (F * phi e^m) (l + m*(d*e)) := by
  induction m with
  | zero => simpa
  | succ m ih =>
    rw [pow_succ,←mul_assoc,Nat.succ_mul,←Nat.add_assoc]
    exact filter_next ih hd he hne hz

theorem filter_product {s : Finset ℕ} {μ : ℕ → ℕ} (hd : 0 < d)
    (hs : ∀ i ∈ s, 0 < i ∧ i ≠ d) (hz : IsPrimitiveRoot z d) :
    Filters d z (∏ i ∈ s, phi i^μ i) (∑ i ∈ s, μ i*(d*i)) := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty,sum_empty]; exact trivial_filter (hz.norm'_eq_one hd.ne')
  | @insert x s hn ih =>
    rw [prod_insert hn,sum_insert hn,mul_comm,add_comm]
    have h := hs x (mem_insert_self ..)
    exact filter_power (ih fun i hi => hs i (mem_insert_of_mem hi)) hd h.1 h.2 hz

end
end Shortest.Frequency
