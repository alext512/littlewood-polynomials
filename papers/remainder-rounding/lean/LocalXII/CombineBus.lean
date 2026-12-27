import LocalXII.OneShift

namespace LocalXII
open Polynomial Finset Arithmetic
noncomputable section

namespace Circuit
open Compression
open scoped Classical
variable {B : Type} [CommRing B] {ι κ τ α : Type} {s m D n j e a b R : ℕ}

/-- Left inputs are the formal variable followed by the s trace values.
    Right inputs are the scaled short coefficients. -/
abbrev Band (j D : ℕ) := Fin (j+1) × Fin (D^3+1)
abbrev Pins (s j D : ℕ) := Bus s ⊕ Band j D

def runBand (spos : 0 < s) (j D n b : ℕ) (u : Band j D) :=
  let a := stride n j*u.1.val + u.2.val
  term (B:=B) spos (.inl none : Pins s j D) (fun i => .inl (some i)) (.inr u)
    (Spec.digits n) a (min (n/2) (b-a))

def network (spos : 0 < s) (j D n b : ℕ) (x : Pins s j D → B) (_ : Unit) :=
  ∑ u : Band j D, runBand spos j D n b u x ()

theorem network_cost (spos : 0 < s) (j D n b : ℕ) :
    Gates (network (B:=B) spos j D n b) (phaseBudget s D n j) := by
  let bill := 2*Spec.digits n*(4*s+2)+2
  have bulk : ∀ u, Gates (runBand (B:=B) spos j D n b u) bill :=
    fun u => term_cost spos _ _ _ _ _ _
  have finish := Scalar.sum (f:=fun i : Band j D => fun x : (Band j D × Unit → B) => x (i,()))
    (fun i => Scalar.read (i,())) univ
  have pay := (constant bulk).chain (single finish)
  simp only [card_univ,Fintype.card_prod,Fintype.card_fin,bill] at pay
  unfold phaseBudget
  rw [show (j+1)*(D^3+1)*(2*Spec.digits n*(4*s+2)+3) =
    (j+1)*(D^3+1)*(2*Spec.digits n*(4*s+2)+2)+(j+1)*(D^3+1)*(0+1) by ring]
  exact pay

def pins (ev : ℝ[X] →+* B) (s j D n : ℕ) (g : ℕ → ℕ) (Q : ℝ[X]) : Pins s j D → B
  | .inl none => ev X
  | .inl (some i) => ev (C (amplitude s j (stride n j) Q i.val))
  | .inr u => ev (C (weight s D j g u.1.val u.2.val / ((n/2:ℕ):ℝ)))

theorem plugged (ev : ℝ[X] →+* B) (spos : 0 < s) (j D n b : ℕ) (g : ℕ → ℕ) (Q : ℝ[X]) :
    network spos j D n b (pins ev s j D n g Q) () = evaluate ev s D n j b g Q := by
  have h : Loaded s (.inl none) (fun i => .inl (some i)) (pins ev s j D n g Q)
      ev (amplitude s j (stride n j) Q) := ⟨rfl,fun _ => rfl⟩
  rw [network,Fintype.sum_prod_type,evaluate,← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  rw [← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun t _ => ?_
  exact term_eq spos h (w:=.inr (i,t)) rfl b _ _

theorem costed (hs : s ∈ Icc 1 D) {g : ℕ → ℕ} (count : ∑ t ∈ Icc 1 D, g t ≤ D)
    (long : 100*D^7 ≤ n) (small : j ≤ D) (b : ℕ) :
    let P := network (B:=B) (mem_Icc.mp hs).1 j D n b
    Gates P (phaseBudget s D n j) ∧
    phaseBudget s D n j ≤ (D+1)*(D^3+1)*(2*Spec.digits n*(4*D+2)+3) ∧
    ∀ (ev : ℝ[X] →+* B) (Q : ℝ[X]),
      P (pins ev s j D n g Q) () = ev (SignReserve.pack b (smooth s D n j g Q).coeff) :=
  ⟨network_cost _ _ _ _ _,phase_bound (mem_Icc.mp hs).2 small n,fun ev Q =>
    (plugged ev _ _ _ _ _ _ _).trans (compressed ev hs count long small b Q)⟩

end Circuit

end
end LocalXII
