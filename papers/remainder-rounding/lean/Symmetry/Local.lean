import Symmetry.Strides

namespace Symmetry
open Finset

open Polynomial
noncomputable section

/-! The distinguished coefficient has absolute value one. On good
strides the whole expression is integral with absolute value below one. -/

variable {n x q D j k : ℕ} {u : Seq ℝ} {g : Seq ℤ}
    {A : ℤ[X]} {c η : ℝ}

theorem int_vanish {r : ℝ} (h : ∃ z : ℤ, r = (z:ℝ)) (small : |r| < 1) : r = 0 := by
  obtain ⟨z,rfl⟩ := h
  have t : |z| < 1 := by exact_mod_cast small
  obtain ⟨neg,pos⟩ := abs_lt.mp t
  have : z = 0 := by omega
  simp [this]

theorem local_small (bud : Budget A c) (a : |(A.coeff 0 : ℝ)| = 1)
    (nearest : |u 0| ≤ 1/2) (others : ∀ j, 0 < j → j ≤ A.natDegree → |u j| ≤ η)
    (pos : 0 ≤ η) (slack : c*η < 1/2)
    (hz : ∃ z : ℤ, act A u 0 = (z:ℝ)) : |u 0| ≤ c*η := by
  let v : Seq ℝ := fun i => if i = 0 then 0 else u i
  have hv : |act A v 0| ≤ c*η := by
    refine bud.at_index pos ?_
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl|p
    · simpa [v] using pos
    · simpa [v,p.ne'] using others j p hj
  have sep : act A u 0 - act A v 0 = (A.coeff 0 : ℝ) * u 0 := by
    rw [act_range _ _ _ (Nat.lt_succ_self _),act_range _ _ _ (Nat.lt_succ_self _),
      ← sum_sub_distrib,sum_eq_single 0]
    · simp [v]
    · intro i _ ne
      simp [v,ne]
    · simp
  have absEq := congrArg (fun z : ℝ => |z|) sep
  simp only [abs_mul, a, one_mul] at absEq
  have tiny : |act A u 0| < 1 := by
    have := abs_sub_le (act A u 0) (act A v 0) 0
    rw [sub_zero,sub_zero,absEq] at this
    linarith
  rw [int_vanish hz tiny,zero_sub,abs_neg] at absEq
  exact absEq.ge.trans hv

theorem uniform_small (f : Plain k (u - liftZ g)) (near : ∀ i < n, |u i| ≤ 1/2)
    (bud : Budget A c) (a : |(A.coeff 0 : ℝ)| = 1)
    (ord : delta 1 ^ k ∣ A) (wid : A.natDegree ≤ D)
    (size : 2*(D*q) ≤ n) (pos : 0 ≤ η) (slack : c*η < 1/2)
    (hs : (D:ℝ)*(∑ i ∈ range n, u i ^ 2) < q*η^2) :
    ∀ x < n, |u x| ≤ c*η := by
  intro x hx
  obtain ⟨back,hr⟩ := stride_room size hx
  obtain ⟨b,_,h,good⟩ := stride_good pos hr hs
  have z := sample_integral f ord back x b
    (fun hb => (Nat.mul_le_mul wid h).trans (hr.2.1 hb))
  have e : sampleAt back x b 0 = x := by simp [sampleAt]
  have p := local_small (u := u ∘ sampleAt back x b) bud a
    (by simpa only [Function.comp_apply,e] using near x hx)
    (fun j hj hq => good j hj (hq.trans wid)) pos slack z
  simpa only [Function.comp_apply,e] using p

end

end Symmetry
