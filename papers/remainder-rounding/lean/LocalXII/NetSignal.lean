import LocalXII.NetEstimate
import LocalXII.NetIsolation

namespace LocalXII
open Polynomial Finset
noncomputable section

namespace Sampling
open scoped Classical
variable {d n r m k j i u q b t a h v : ℕ} {p : ℂ[X]} {x y : ℝ}
variable {S : Finset ℂ} {P : ℂ → ℂ[X]} {z : ℂ} {H F : ℝ}
def signal (S : Finset ℂ) (P : ℂ → ℂ[X]) (i : ℕ) :=
  fixed S (fun z => eval (i:ℂ) (P z)) i

theorem Turn.budget (h : Turn S d m) {c : ℂ → ℂ}
    (cap : ∀ z ∈ S, ‖c z‖ ≤ x) (t : ℕ) :
    ‖fixed S c t‖ ≤ S.card * x := by
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul,← Finset.sum_const]
  exact sum_le_sum fun z hz => by simpa [norm_mul,norm_pow,h.unit z hz] using cap z hz

theorem Turn.variation (h : Turn S d m) (deg : ∀ z ∈ S, (P z).natDegree < d)
    (hd : 0 < d) (hm : 0 < m) (room : 32*(d+1)^6*m < n) (hi : i < n) (hz : z ∈ S)
    (cap : ∀ j, j*m<n → ‖signal S P (j*m)‖ ≤ F) (nn : 0 ≤ H)
    (hb : ∀ z ∈ S, ∀ t < n, ‖eval (t:ℂ) (P z)‖ ≤ H) :
    ‖eval (i:ℂ) (P z)‖ ≤ F + H/2 := by
  obtain ⟨a,ha⟩ := side hd hm room hi
  refine h.extract (a:=a) (c:=fun z => eval (i:ℂ) (P z)) hz ?_
  intro j hj
  obtain ⟨lt,near⟩ := ha j hj
  let c := fun z => eval (i:ℂ) (P z) - eval (↑((a+j)*m:ℕ):ℂ) (P z)
  have hc : ∀ z ∈ S, ‖c z‖ ≤ H/(2*d) := by
    intro w hw
    unfold c
    rw [norm_sub_rev]
    exact difference (deg w hw) hm hi near nn (hb w hw)
  have eq : fixed S (fun w => eval (i:ℂ) (P w)) ((a+j)*m) =
      signal S P ((a+j)*m) + fixed S c ((a+j)*m) := by
    simp only [signal,fixed,c,sub_mul,sum_sub_distrib]
    abel
  rw [eq]
  refine (norm_add_le _ _).trans (add_le_add (cap (a+j) lt) ((h.budget hc _).trans ?_))
  calc
    _ ≤ (d:ℝ) * (H/(2*d)) := by gcongr; exact h.size
    _ = H/2 := by field_simp; ring

end Sampling

end
end LocalXII
