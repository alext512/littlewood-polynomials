import Residues.Assembly

open Finset
namespace Residues
noncomputable section

variable {K L : Type*} [Field K] [Field L]

/-- View the same data in another field, for instance real samples in
a complex phase calculation. -/
def liftWord (e : K →+* L) (u : Seq K) := u.mapRange e e.map_zero

theorem lift_apply (e : K →+* L) (u : Seq K) (j : ℤ) :
    liftWord e u j = e (u j) := rfl

theorem lift_score (e : K →+* L) (u : Seq K) (f : ℤ → L) :
    score (liftWord e u) f = ∑ i ∈ u.support, e (u i) * f i := by
  unfold score liftWord
  exact Finsupp.sum_mapRange_index (fun i => zero_mul _)

theorem lift_mass (e : K →+* L) (u : Seq K) : mass (liftWord e u) = e (mass u) := by
  rw [mass,mass,lift_score,score_eq]
  simp only [mul_one,map_sum]

theorem lift_mean (e : K →+* L) (q : ℕ) (f : ℕ → K) :
    mean q (fun k => e (f k)) = e (mean q f) := by
  rw [mean,mean,map_div₀,map_sum,map_natCast]

theorem lift_centered (e : K →+* L) {R : Finset ℕ} {g : ℕ → ℕ → K}
    (c : Centered R g) : Centered R (fun p j => e (g p j)) := by
  intro p hp
  rw [lift_mean,c p hp,map_zero]

theorem lift_average (e : K →+* L) (u : Seq K) (J m : ℕ) :
    liftWord e (average J m u) = average J m (liftWord e u) := by
  ext j
  simp only [lift_apply,average_value,map_div₀,map_sum,map_natCast]

theorem lift_chain (e : K →+* L) (u : Seq K) (J : ℕ) (ms : List ℕ) :
    liftWord e (chain J ms u) = chain J ms (liftWord e u) := by
  induction ms generalizing u with
  | nil => rfl
  | cons _ _ ih => rw [chain,chain,ih,lift_average]

theorem lift_output (e : K →+* L) (J : ℕ) (ms : List ℕ) (R : Finset ℕ)
    (g : ℕ → ℕ → K) (S : K) (v l : Seq K) :
    liftWord e (output J ms R g S v l) =
      output J ms R (fun p i => e (g p i)) (e S) (liftWord e v) (liftWord e l) := by
  ext j
  rw [lift_apply,output_value,output_value,← lift_chain,← lift_chain,lift_apply,lift_apply,
    map_add,map_mul,map_div₀,map_sum]

end
end Residues
