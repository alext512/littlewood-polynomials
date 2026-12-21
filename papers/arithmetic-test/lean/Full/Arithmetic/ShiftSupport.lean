import Arithmetic.ProductMeans
import Residues.Readout

/-! Control the exact support after single and pair shifts on the zero extension. -/
namespace Arithmetic.ContinuousTime
open Finset
noncomputable section

def pack (n : ℕ) (u : ℕ → ℝ) : Residues.Seq ℝ :=
  Finsupp.onFinset ((range n).image (Nat.cast : ℕ → ℤ))
    (fun j => if 0 ≤ j ∧ j < (n:ℤ) then u j.toNat else 0) (by
      intro j hj
      dsimp only at hj
      split_ifs at hj with h
      · exact mem_image.mpr ⟨j.toNat, mem_range.mpr ((Int.toNat_lt h.1).mpr h.2),
          Int.toNat_of_nonneg h.1⟩
      · contradiction)

def Window (n : ℕ) (v : Residues.Seq ℝ) :=
  ∀ j : ℤ, ¬ (0 ≤ j ∧ j < (n:ℤ)) → v j = 0

variable {n J : ℕ} {u : ℕ → ℝ} {ms : List ℕ} {v l : Residues.Seq ℝ}

theorem pack_value (n : ℕ) (u : ℕ → ℝ) (j : ℤ) :
    pack n u j = if 0 ≤ j ∧ j < (n:ℤ) then u j.toNat else 0 :=
  Finsupp.onFinset_apply

theorem pack_site {j : ℕ} (hj : j < n) : pack n u j = u j := by
  simp [pack_value,hj]

theorem pack_window (n : ℕ) (u : ℕ → ℝ) : Window n (pack n u) := by
  intro j hj
  rw [pack_value,if_neg hj]

theorem Window.modulate (h : Window n v) (W : ℤ → ℝ) :
    Window n (Residues.modulate v W) := by
  intro j hj
  rw [Residues.modulate_value,h j hj,zero_mul]

theorem Window.average (h : Window n v) (J m : ℕ) :
    Window (n+m*J) (Residues.average J m v) := by
  intro j hj
  rw [Residues.average_value]
  apply div_eq_zero_iff.mpr
  left
  refine sum_eq_zero fun d hd => h _ ?_
  have hle : (d:ℤ)*J ≤ (m:ℤ)*J := by exact_mod_cast Nat.mul_le_mul_right J (mem_range.mp hd).le
  have hp : (0:ℤ) ≤ d*J := by positivity
  push_cast at hj
  omega

theorem Window.chain (h : Window n v) (J : ℕ) (ms : List ℕ) :
    Window (n+ms.sum*J) (Residues.chain J ms v) := by
  induction ms generalizing n v with
  | nil => simpa [Residues.chain] using h
  | cons m ms ih =>
    rw [Residues.chain,List.sum_cons,add_mul,← add_assoc]
    exact ih (h.average J m)

theorem Window.output (hv : Window n v) (hl : Window n l)
    (J : ℕ) (ms : List ℕ) (R : Finset ℕ) (g : ℕ → ℕ → ℝ) (S : ℝ) :
    Window (n+ms.sum*J) (Residues.output J ms R g S v l) := by
  intro j hj
  rw [Residues.output_value,hv.chain J ms j hj,hl.chain J ms j hj,zero_div,zero_mul,add_zero]

theorem Window.expand {K : Type*} [AddCommMonoid K] (h : Window n v)
    (f : ℤ → ℝ → K) (hz : ∀ j, f j 0 = 0) :
    ∑ j ∈ v.support, f j (v j) = ∑ j ∈ range n, f j (v j) := by
  have hs : v.support ⊆ (range n).image (Nat.cast : ℕ → ℤ) := by
    intro j hj
    have hh := Finsupp.mem_support_iff.mp hj
    have hw : 0 ≤ j ∧ j < (n:ℤ) := by_contra fun e => hh (h j e)
    exact mem_image.mpr ⟨j.toNat, mem_range.mpr ((Int.toNat_lt hw.1).mpr hw.2),
      Int.toNat_of_nonneg hw.1⟩
  rw [sum_subset hs (by
    intro j _ hj
    rw [(not_ne_iff.mp (mt Finsupp.mem_support_iff.mpr hj)),hz])]
  exact sum_image (f := fun j => f j (v j)) (fun _ _ _ _ h' => Int.ofNat_injective h')

theorem Window.evaluate (h : Window n v) (z : ℂ) :
    Residues.evaluation Complex.ofRealHom v z = ∑ j ∈ range n, (v j:ℂ)*z^j := by
  rw [Residues.evaluation,h.expand (fun j x => Complex.ofRealHom x * z^j) (by simp)]
  simp

theorem pack_mass (n : ℕ) (u : ℕ → ℝ) :
    Residues.mass (pack n u) = ∑ j ∈ range n, u j := by
  rw [Residues.mass,Residues.score,Finsupp.sum,
    (pack_window n u).expand (fun _ x => x * 1) (by simp)]
  exact sum_congr rfl fun j hj => by rw [pack_site (mem_range.mp hj),mul_one]

theorem pack_slack {F : Profile} {ρ : ℝ} (hJ : 0 < J) (hf : Bounded J F (1-ρ))
    (hr : 0 ≤ ρ) (hr' : ρ ≤ 1) (n : ℕ) :
    Residues.Slack ρ (pack n (read n J F)) (pack n (read n J (spare F))) := by
  intro j
  rw [pack_value,pack_value]
  split_ifs with h
  · obtain ⟨ha,hb⟩ := hf.read_both hJ ((Int.toNat_lt h.1).mpr h.2)
    exact ⟨hr.trans ha,by linarith,hb⟩
  · simp [sub_nonneg.mpr hr']

end
end Arithmetic.ContinuousTime
