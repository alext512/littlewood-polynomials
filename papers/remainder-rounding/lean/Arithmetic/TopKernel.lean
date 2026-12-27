import Arithmetic.TopChoice

/-! The multiplier of (X−1)^k at one can be corrected explicitly. A
constant stride of eight more than absorbs the cost of the other factors. -/
namespace Arithmetic
open Finset Polynomial
noncomputable section

def topWave (m n k : ℕ) (s : Finset ℕ) (v : ℝ) : ℂ[X] :=
  C ((v:ℂ) * (scalarProduct m k s:ℂ) / (8:ℂ)^k) *
    (((X^8-1)^k * packet 1 1 (m^5) (k+1)) * window 1 (n/4))

variable {m n k : ℕ} {a v : ℝ} {s : Finset ℕ}

theorem top_control (hm : Room m) (k : ℕ) :
    Controlled ((X^8-1)^k * packet 1 1 (m^5) (k+1))
      (k * 8 + m^5 * ((k+1) * (m^5*m^5))) (2^k) := by
  have he : 1 ≤ m := (by decide : 1 ≤ 64).trans hm.1
  have hc := (controlled_diff (z := 1) norm_one 8).pow k
  rw [C_1] at hc
  simpa only [mul_one] using hc.mul (packet_control (by decide : 0 < 1)
    (one_le_pow₀ (n := 5) he) IsPrimitiveRoot.one (k+1))

theorem topWave_degree (hm : Space m) (hn : InBlock m n) (hk : k ≤ cap m)
    (s : Finset ℕ) (v : ℝ) :
    (topWave m n k s v).natDegree < n := by
  have hc := (top_control hm.room k).mul (window_control (z := 1) norm_one (hm.window hn))
  refine (natDegree_C_mul_le _ _).trans_lt (hc.degree.trans_lt ?_)
  have := hm.eight hn hk
  have := hm.operator hn hk
  have := hn.pos
  omega

theorem topWave_bound (hm : Space m) (hn : InBlock m n) (hk : k ≤ cap m)
    (ha : Allowed m a) (hs : s ⊆ extra m k) (hv : |v| ≤ 4) :
    CoeffBound (topWave m n k s v) (delta m a / 4) := by
  have hc := (top_control hm.room k).coeff _ _ (window_coeff (z := 1) norm_one (hm.window hn))
  refine (hc.scale _).mono ?_
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (top_amplitude hm.toRegular hk hs hv)
    (by positivity)).trans (small_final hm hn ha)

theorem topWave_congr (hm : Space m) (hn : InBlock m n) (hk : k ≤ cap m)
    (ha : Allowed m a) (hs : retained m k a ⊆ s) (ht : s ⊆ extra m k) (v : ℝ) :
    (X-1) * (pad m k s).map toC ∣ topWave m n k s v - (pad m k s).map toC * C (v:ℂ) := by
  obtain ⟨G,hG⟩ := packet_for_top hm.room hk ht
  let c := scalarProduct m k s
  have hg : (c:ℂ) * eval 1 G = 1 := by
    have hh := congrArg (eval 1) hG
    rw [packet_at (by decide : 0 < 1) IsPrimitiveRoot.one,eval_mul,eval_one_map,
      product_eval _ _ (fun i hi => powers_primePow (ht hi))] at hh
    simpa [c,toC] using hh.symm
  let U := ones ℂ 8
  have hu : X^8 - (1:ℂ[X]) = (X-1)*U := by rw [mul_comm]; exact (geom_sum_mul X 8).symm
  have hu1 : eval 1 U = (8:ℂ) := by simp [U,ones,eval_finset_sum]
  let Z := C ((v:ℂ) * (c:ℂ) / 8^k) * U^k * G * window 1 (n/4)
  have hz : eval 1 Z = (v:ℂ) := by
    unfold Z
    rw [eval_mul,eval_mul,eval_mul,eval_C,eval_pow,hu1,
      window_at one_ne_zero (hm.window hn),mul_one,
      div_mul_cancel₀ _ (pow_ne_zero _ (by norm_num : (8:ℂ) ≠ 0)),mul_assoc,hg,mul_one]
  have hw : topWave m n k s v = (pad m k s).map toC * Z := by
    rw [topWave,hG,hu,mul_pow,pad_eq hm.room hk ha hs ht,Polynomial.map_mul,
      Polynomial.map_pow,Polynomial.map_sub,map_X,Polynomial.map_one]
    unfold Z c
    ring
  have hz0 : (X-1) ∣ Z - C (v:ℂ) := by
    rw [← C_1,dvd_iff_isRoot,IsRoot,eval_sub,eval_C,hz,sub_self]
  rw [hw,← mul_sub,mul_comm (X-1)]
  exact mul_dvd_mul_left _ hz0

theorem top_real (hm : Space m) (hn : InBlock m n) (hk : k ≤ cap m)
    (ha : Allowed m a) (hs : retained m k a ⊆ s) (ht : s ⊆ extra m k) (hv : |v| ≤ 4) :
    ∃ B : ℝ[X], B.natDegree < n ∧ (∀ j, |B.coeff j| ≤ delta m a / 4) ∧
      (X-1) * (pad m k s).map toReal ∣ B - (pad m k s).map toReal * C v := by
  refine ⟨project (topWave m n k s v), (project_degree _).trans_lt
    (topWave_degree hm hn hk s v), (topWave_bound hm hn hk ha ht hv).project, project_congr ?_⟩
  rw [Polynomial.map_mul,Polynomial.map_sub,map_X,Polynomial.map_one,rC_toReal,
    Polynomial.map_mul,rC_toReal,map_C]
  exact topWave_congr hm hn hk ha hs ht v

end
end Arithmetic
