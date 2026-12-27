import XII.Support
import XII.Quantize

/-! The actual prescribed value at t and the pointwise discrepancy identity. -/
namespace XII
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

variable {P Q r n k L t Z : ℕ} {τ γ : ℝ} {G : ℤ[X]} {z : ℂ}

structure Tuned (P Q r n k L t Z : ℕ) (τ : ℝ) : Prop
    extends Companion P Q r n k L t where
  quant : Quantized n k t τ
  edge : Edge P n k Z
  time : t = reservedTime P Z

theorem Family.tuned (h : Family P Q) (hg : 0 < γ) :
    ∀ᶠ r : ℕ in atTop, ∃ t Z, Tuned P Q r (sites P Q r) (demand Q r) (horizon r) t Z
      (tolerance (sites P Q r) r γ) := by
  filter_upwards [h.companion,h.quantized hg] with r ht hh
  obtain ⟨t,ht⟩ := ht
  obtain ⟨Z,hz,he⟩ := ht.choice
  exact ⟨t,Z,ht,hh _ ht,hz,he⟩

theorem Tuned.support (h : Tuned P Q r n k L t Z τ) : Spectral t (pulse P Z) := by
  rw [h.time]
  exact h.edge.support h.left

theorem Tuned.p_dvd (h : Tuned P Q r n k L t Z τ) : P ∣ n :=
  (dvd_mul_right P Q).trans h.s_dvd

def scaled (P Z n k t : ℕ) (τ : ℝ) (i : ℕ) :=
  (intensity n k t τ:ℂ)*pulse P Z i

def assigned (P Z n k t : ℕ) (τ : ℝ) : ℤ[X] :=
  (units n k t τ:ℤ[X]) * wordPoly ℤ t (pattern P Z)

theorem Tuned.scaled_test (h : Tuned P Q r n k L t Z τ) (hz : z^t = 1) :
    testAt n (scaled P Z n k t τ) z = aeval z (assigned P Z n k t τ) := by
  have he : testAt n (scaled P Z n k t τ) z = intensity n k t τ * testAt n (pulse P Z) z := by
    simp only [testAt,scaled,mul_assoc,mul_sum]
  rw [he,test_blocks h.pos_t h.support.periodic h.period hz,← mul_assoc,assigned,
    _root_.map_mul,map_natCast,test_int]
  have hx := congrArg Complex.ofReal (intensity_identity h.npos h.period k τ)
  rw [Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_natCast] at hx
  rw [hx]
  rfl

theorem int_test (hg : G.natDegree < n) (z : ℂ) :
    testAt n (fun i => (G.coeff i:ℂ)) z = aeval z G := by
  rw [← test_int,F167.on_sites hg]

def penalty (P Z : ℕ) (G : ℤ[X]) (i : ℕ) : ℝ :=
  if selected P i then 0 else ‖(G.coeff i:ℂ)-pulse P Z i‖

theorem penalty_nonneg (P Z : ℕ) (G : ℤ[X]) (i : ℕ) : 0 ≤ penalty P Z G i := by
  unfold penalty
  split
  · exact le_rfl
  exact norm_nonneg _

theorem penalty_cast (hp : IsPrimePow P) (hg : Littlewood n G) {i : ℕ} (hi : i < n)
    (Z k t : ℕ) (τ : ℝ) :
    (penalty P Z G i : ℂ) =
      ((1-intensity n k t τ)*(1-blank P i):ℝ) -
        pulse P Z i * ((G.coeff i:ℂ)-scaled P Z n k t τ i) := by
  by_cases hh : selected P i
  · simp [penalty,scaled,blank,pulse,hh,pattern_zero hp hh]
  rcases hg.2 i hi with he|he <;> rcases pattern_sign hp hh Z with hx|hx <;>
    norm_num [penalty,blank,scaled,pulse,he,hx,hh] <;> ring

end
end XII
