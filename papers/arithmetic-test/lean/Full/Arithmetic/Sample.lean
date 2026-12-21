import Arithmetic.Stencil
import Symmetry.Local

/-! Transfer from the row recurrence to arbitrary signed strides on a
finite interval. -/
namespace Arithmetic
open Finset Polynomial
open Symmetry (act sampleAt liftZ)
noncomputable section

variable {n k b x D q : ℕ} {u : ℕ → ℝ} {g : ℕ → ℤ} {P A : ℤ[X]} {c η : ℝ}

theorem stretch_action {R : Type} [CommRing R] (A : ℤ[X]) (v : ℕ → R) (x b : ℕ) :
    act (expand ℤ b A) v x = act A (fun j => v (x+j*b)) 0 := by
  conv_lhs =>
    rw [← word_of_coeff (Nat.succ_pos A.natDegree) (by omega : A.natDegree ≤ A.natDegree+1-1)]
  rw [Symmetry.act_range A _ _ (Nat.lt_succ_self _)]
  simp only [wordPoly,_root_.map_sum,_root_.map_mul,expand_C,_root_.map_pow,
    expand_X,← pow_mul,Symmetry.act_sum,sum_apply,Symmetry.act_mul,Symmetry.act_C,
    Symmetry.act_Xpow,zero_add]
  exact sum_congr rfl fun j _ => by rw [Nat.mul_comm b j]

theorem Recurs.mirror (hu : Recurs n (P.map toReal) u) (hp : P.Monic)
    (hr : P.reverse = C ((-1:ℤ)^k) * P) :
    Recurs n (P.map toReal) (fun j => u (n-1-j)) := by
  have h := hu.reflect (cast_reverse hp hr)
  rcases Nat.even_or_odd k with he|ho
  · exact h.congr fun i _ => by rw [reflectSeq,he.neg_one_pow,one_mul]
  · exact h.neg.congr fun i _ => by rw [Pi.neg_apply,reflectSeq,ho.neg_one_pow,neg_one_mul,neg_neg]

theorem Tiny.action (h : Tiny P A D) (hu : Recurs n (P.map toReal) u)
    (hx : x + A.natDegree*b < n) :
    act A (fun j => u (x+j*b)) 0 = 0 := by
  have he := hu.of_dvd (Polynomial.map_dvd toReal (h.stretches b))
  have hg : x + ((expand ℤ b A).map toReal).natDegree < n :=
    (Nat.add_le_add_left natDegree_map_le _).trans_lt (by rwa [natDegree_expand])
  have hw := he x hg
  rw [drive_act,stretch_action] at hw
  exact hw

theorem Tiny.sample (h : Tiny P A D) (hu : Recurs n (P.map toReal) u)
    (hp : P.Monic) (hr : P.reverse = C ((-1:ℤ)^k) * P)
    {back : Bool} (hrm : Symmetry.room n x q D back) (hb : b ≤ q) :
    act A (u ∘ sampleAt back x b) 0 = 0 := by
  have hw := Nat.mul_le_mul h.degree hb
  cases back
  · exact h.action hu ((Nat.add_le_add_left hw x).trans_lt (hrm.2.2 rfl))
  · have hs := hw.trans (hrm.2.1 rfl)
    have hx := hrm.1
    have hc := h.action (x := n-1-x) (b := b) (hu.mirror hp hr) (by omega)
    rw [← hc]
    apply Symmetry.act_congr
    intro j hj
    have hh := Nat.mul_le_mul_right b hj
    simp only [Function.comp_apply,sampleAt,if_true,zero_add]
    congr 1
    omega

theorem Tiny.integral (h : Tiny P A D) (hu : Recurs n (P.map toReal) (u-liftZ g))
    (hp : P.Monic) (hr : P.reverse = C ((-1:ℤ)^k) * P)
    {back : Bool} (hrm : Symmetry.room n x q D back) (hb : b ≤ q) :
    ∃ z : ℤ, act A (u ∘ sampleAt back x b) 0 = (z:ℝ) := by
  have he := h.sample hu hp hr hrm hb
  change act A ((u ∘ sampleAt back x b) - liftZ (g ∘ sampleAt back x b)) 0 = 0 at he
  unfold liftZ at he
  rw [Symmetry.act_minus,Pi.sub_apply,Symmetry.act_cast,sub_eq_zero] at he
  exact ⟨_,he⟩

theorem Tiny.uniform (h : Tiny P A D) (hu : Recurs n (P.map toReal) (u-liftZ g))
    (hp : P.Monic) (hr : P.reverse = C ((-1:ℤ)^k) * P)
    (near : ∀ i < n, |u i| ≤ 1/2) (size : 2*(D*q) ≤ n)
    (pos : 0 ≤ η) (slack : ((D:ℝ)+1)*η < 1/2)
    (hs : (D:ℝ)*(∑ i ∈ range n, u i ^ 2) < q*η^2) :
    ∀ x < n, |u x| ≤ ((D:ℝ)+1)*η := by
  intro x hx
  obtain ⟨back,hrm⟩ := Symmetry.stride_room size hx
  obtain ⟨b,_,hb,good⟩ := Symmetry.stride_good pos hrm hs
  have z := h.integral hu hp hr hrm hb
  have e : sampleAt back x b 0 = x := by simp [sampleAt]
  have hw := Symmetry.local_small (u := u ∘ sampleAt back x b) h.cost h.cst
    (by simpa only [Function.comp_apply,e] using near x hx)
    (fun j hj hq => good j hj (hq.trans h.degree)) pos slack z
  simpa only [Function.comp_apply,e] using hw

end
end Arithmetic
