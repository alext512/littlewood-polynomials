import F167.Target

/-! Adapt the prefix mass argument of Paper VI to arbitrary lengths and remove both reflections. -/
namespace F167
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section
open Arithmetic.Fourier Biased

variable {p q n : ℕ} {σ : ℤ} {δ : ℝ}

/-- The center of an odd word stays in the determining prefix. -/
theorem prefix_inj (hp : q ≤ p) (f g : Bits (p+q))
    (hf : reflects (p+q) σ (signs f)) (hg : reflects (p+q) σ (signs g))
    (he : (fun i : Fin p => f (Fin.castAdd q i)) = fun i => g (Fin.castAdd q i)) : f = g := by
  have eq : ∀ i < p, signs f i = signs g i := by
    intro i hi
    have e := congrFun he ⟨i,hi⟩
    simp only [signs,dif_pos (show i < p+q by omega)]
    exact congrArg (fun b : Bool => if b then (1:ℤ) else -1) e
  apply signs_eq
  intro i hi
  by_cases h : i < p
  · exact eq i h
  let j := p+q-1-i
  have hj : j < p := by unfold j; omega
  have hj' : j < p+q := by omega
  rw [show i = p+q-1-j by unfold j; omega,hf j hj',hg j hj',eq j hj]

theorem prefix_mass (hp : q ≤ p) {w : Bias (p+q)}
    (hδ : 0 ≤ δ) (hw : ∀ i, |w i| ≤ 1-δ)
    (S : Finset (Sample (p+q))) (hs : ∀ f ∈ S, reflects (p+q) σ (signs f)) :
    ∑ f ∈ S, weight w f ≤ Real.exp (-δ/2 * q) := by
  let v : Bias p := fun i => w (Fin.castAdd q i)
  let v' : Bias q := fun i => w (Fin.natAdd p i)
  let π : Sample (p+q) → Sample p := fun f i => f (Fin.castAdd q i)
  have hv : bounded v := fun i => (hw _).trans (sub_le_self _ hδ)
  have hi : Set.InjOn π (S : Set (Sample (p+q))) :=
    fun f hf g hg e => prefix_inj hp f g (hs f hf) (hs g hg) e
  calc
    _ ≤ ∑ f ∈ S, weight v (π f) * Real.exp (-δ/2*q) := by
      apply sum_le_sum
      intro f _
      rw [weight,Fin.prod_univ_add]
      exact mul_le_mul_of_nonneg_left (single_le (w := v') hδ (fun i => hw _)
        (fun i => f (Fin.natAdd p i))) (weight_nonneg hv (π f))
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_of_le_one_left (Real.exp_pos _).le (mass_of_inj hv π hi)

theorem one_reflection {w : Bias n} (hδ : 0 ≤ δ) (hw : ∀ i, |w i| ≤ 1-δ)
    (S : Finset (Sample n)) (hs : ∀ f ∈ S, reflects n σ (signs f)) :
    ∑ f ∈ S, weight w f ≤ Real.exp (-δ/2 * (n/2:ℕ)) := by
  have hu : n = (n - n/2) + n/2 := by omega
  generalize he : n/2 = q
  generalize hp : n-q = p
  have he' : n = p+q := by omega
  have hh : q ≤ p := by omega
  subst n
  exact prefix_mass hh hδ hw S hs

theorem two_reflections {w : Bias n} (hδ : 0 ≤ δ) (hw : ∀ i, |w i| ≤ 1-δ)
    (S : Finset (Sample n))
    (hs : ∀ f ∈ S, reflects n 1 (signs f) ∨ reflects n (-1) (signs f)) :
    ∑ f ∈ S, weight w f ≤ 2 * Real.exp (-δ/2 * (n/2:ℕ)) := by
  let P := fun f : Sample n => reflects n 1 (signs f)
  rw [← sum_filter_add_sum_filter_not S P,two_mul]
  exact add_le_add (one_reflection (σ:=1) hδ hw _ fun _ hf => (mem_filter.mp hf).2)
    (one_reflection (σ:=-1) hδ hw _ fun f hf =>
      (hs f (mem_filter.mp hf).1).resolve_left (mem_filter.mp hf).2)

end
end F167
