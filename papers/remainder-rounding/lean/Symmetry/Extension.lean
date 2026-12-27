import Symmetry.Local

namespace Symmetry
open Finset

open Polynomial
noncomputable section

/-! Extension is applied to the integer correction, so it preserves
both integrality and the original polynomial everywhere. -/

variable {n k B : ℕ} {u : Seq ℝ} {g : Seq ℤ}

def prolong (A : ℤ[X]) (n : ℕ) (g : Seq ℤ) (i : ℕ) : ℤ :=
  if i < n then g i else
    - ∑ j ∈ range A.natDegree, A.coeff j *
      (if _h : i-A.natDegree+j < i then prolong A n g (i-A.natDegree+j) else 0)
termination_by i

theorem prolong_start (A : ℤ[X]) {i : ℕ} (h : i < n) :
    prolong A n g i = g i := by
  rw [prolong,if_pos h]

theorem prolong_kill {A : ℤ[X]} (a : A.Monic)
    (h : ∀ i, i+A.natDegree < n → act A g i = 0) : act A (prolong A n g) = 0 := by
  funext i
  by_cases t : i + A.natDegree < n
  · rw [act_agree (n := n) (v := g) (fun _ e => prolong_start _ e) t]
    exact h i t
  change act A (prolong A n g) i = 0
  rw [act_range _ _ _ (Nat.lt_succ_self _),sum_range_succ,a.coeff_natDegree,
    Int.cast_one,one_mul]
  have eq : prolong A n g (i+A.natDegree) =
      -(∑ j ∈ range A.natDegree, (A.coeff j : ℤ) * prolong A n g (i+j)) := by
    conv => lhs; rw [prolong, if_neg t]
    congr 1
    apply sum_congr rfl
    intro j hj
    have := mem_range.mp hj
    rw [dif_pos (by omega),Nat.add_sub_cancel]
  rw [eq]
  simp

theorem zero_stencil {A : ℤ[X]} {c η : ℝ} (f : Plain k (u - liftZ g))
    (ord : delta 1 ^ k ∣ A) (bud : Budget A c) (small : ∀ i < n, |u i| ≤ η)
    (pos : 0 ≤ η) (slack : c*η < 1) :
    ∀ i, i+A.natDegree < n → act A g i = 0 := by
  intro i hi
  have t := (bud.at_index (i := i) (u := u) pos
    (by intro j hj; apply small; omega)).trans_lt slack
  rw [f.integral ord] at t
  have e := int_vanish (r := liftZ (act A g) i) ⟨_,rfl⟩ t
  unfold liftZ at e
  exact_mod_cast e

theorem extend_recursion {A : ℤ[X]} (f : Plain k (u - liftZ g))
    (p : 0 < B) (d : A ∣ delta B ^ k)
    (h : ∀ i, i+A.natDegree < n → act A g i = 0) :
    ∃ U : Seq ℝ, ∃ G : Seq ℤ,
      (∀ i < n, U i = u i) ∧ (∀ i < n, G i = g i) ∧
      Plain k (U - liftZ G) ∧ act (delta B ^ k) U = 0 := by
  let G := prolong (delta B ^ k) n g
  have gm : Monic (delta B ^ k) := by
    exact (show Monic (delta B) by simpa [delta] using monic_X_pow_sub_C (1:ℤ) p.ne').pow _
  have g0 : act (delta B ^ k) G = 0 :=
    prolong_kill gm fun _ hi => act_factor d (pow_ne_zero _ (delta_ne p)) h hi
  have onN : ∀ i < n, G i = g i := fun _ e => prolong_start _ e
  refine ⟨u - liftZ g + liftZ G,G,?_,onN,?_,?_⟩
  · intro i hi
    simp [liftZ,onN i hi]
  · rwa [add_sub_cancel_right]
  · rw [act_plus,f.step]
    unfold liftZ
    rw [act_cast,g0]
    funext i
    simp

end

end Symmetry
