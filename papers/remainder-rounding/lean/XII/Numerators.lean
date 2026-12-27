import XII.JetMass
import XII.JetPrice

/-! Prices on the actual grid for every positive exponent loss. Both integral prescriptions satisfy the input conditions. -/
namespace XII.Frame
open Finset Filter Polynomial Arithmetic
open Arithmetic.Legendre
open scoped Classical Topology ComplexConjugate
noncomputable section

variable {P Q n k l r d t Z D j : ℕ} {m : ℕ → ℕ} {H G V U : ℤ[X]} {z : ℂ} {τ A ε : ℝ}

theorem high_price (hk : 0 < k) (hd : d ∈ Icc 1 (4*k)) (hn : 0 < n)
    (hp : Real.log (payment n k d) ≤ ε/2 * Real.log n)
    (hl : 4*level k ≤ ε/2 * Real.log n) :
    highCap n k d / n ≤ decay n (1-ε) := by
  obtain ⟨hd0,hd1⟩ := mem_Icc.mp hd
  have hc := payment_pos n k d
  have hd' := (Real.log_le_log (by exact_mod_cast hd0 : (0:ℝ) < d)
    (Nat.cast_le.mpr hd1)).trans (log_four hk)
  have he := (Real.log_le_log (by norm_num : (0:ℝ) < 4)
    (by exact_mod_cast (show 4 ≤ 4*k by omega) : (4:ℝ) ≤ ↑(4*k:ℕ))).trans (log_four hk)
  rw [highCap,decay,← Real.log_le_log_iff (by positivity) (Real.exp_pos _),
    Real.log_div (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_exp]
  linarith only [he,hd',hp,hl]

structure Prices (Q n k r l : ℕ) (ε : ℝ) : Prop where
  high : ∀ d ∈ Icc 1 (4*k), l < d → 0 < copies n k d →
    highCap n k d / n ≤ decay n (1-ε)
  jets : ∃ A : ℝ, JetControl Q n k r A ∧
    jetMass r * Real.exp (score k Q + jetSlope A Q * r)/(n:ℝ)^(r+1) ≤ decay n (1/2-ε)

theorem prices (h : Family P Q) (he : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, Prices Q (sites P Q r) (demand Q r) r (horizon r) ε := by
  obtain ⟨A,hA⟩ := cheb_exists
  filter_upwards [h.balanced,h.pay_high (half_pos he),h.level_height 4 (half_pos he),
    h.jet_control hA,mass_small h (jetSlope A Q) he] with r hb hp hl hj hm
  refine ⟨fun d hd hu hc => high_price hb.pos hd hb.npos (hp d hu hc) hl,
    A,hj,jet_decay hb.npos hb.depth_le hm⟩

structure Face (Q n k r : ℕ) (m : ℕ → ℕ) (G H : ℤ[X]) : Prop where
  grade : H.natDegree < n
  sub : ∀ d, m d ≤ copies n k d
  match_rows : ∀ d ∈ Icc 1 (4*k), d ≠ Q → cyclotomic d ℤ^m d ∣ H-G
  vanishes : cyclotomic Q ℤ^r ∣ H
  bounds : ∀ A : ℝ, JetControl Q n k r A → ∀ z : ℂ, IsPrimitiveRoot z Q →
    ‖aeval z (hasseDeriv r H)‖ ≤ Real.exp (score k Q + jetSlope A Q * r) ∧
    ‖aeval z (hasseDeriv (r+1) H)‖ ≤ Real.exp (score k Q + jetSlope A Q * r)

theorem full_face (h : Tuned P Q r n k l t Z τ) (g : FullData P Q n k l t Z τ G) :
    Face Q n k r (copies n k) G G := by
  refine ⟨g.word.grade,fun _ => le_rfl,fun _ _ _ => by rw [sub_self]; exact dvd_zero _,
    (pow_dvd_pow _ (by omega : r ≤ r+2)).trans (g.at_Q h),?_⟩
  intro A _ z hz
  rw [jet_zero h.right.pos hz (g.at_Q h) (by omega : r < r+2),
    jet_zero h.right.pos hz (g.at_Q h) (by omega : r+1 < r+2),norm_zero]
  exact ⟨(Real.exp_pos _).le,(Real.exp_pos _).le⟩

theorem bad_face (h : Tuned P Q r n k l t Z τ) (g : FullData P Q n k l t Z τ G)
    (hd : Deletion P Q n k m) (c : Changed n k Q r m G H V U) :
    Face Q n k r m G H :=
  ⟨c.word.grade,hd.le,fun _ hi he => c.other h.toBalanced hd hi he,
    c.lower_Q h hd g,fun _ hc _ hz => c.taylor_price h hd g hc hz⟩

theorem Face.jet (f : Face Q n k r m G H) (p : Prices Q n k r l ε)
    (hq : 0 < Q) (hz : IsPrimitiveRoot z Q) (hj : j ≤ r+1) :
    ‖colSum n j (H.map toC).coeff z‖ ≤ decay n (1/2-ε) := by
  obtain ⟨A,hc,hs⟩ := p.jets
  obtain ⟨hu,hv⟩ := f.bounds A hc _ hz
  exact (jet_coord f.grade hq hz f.vanishes hu hv hj).trans hs

end
end XII.Frame
