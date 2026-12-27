import XII.Rows

/-! A common matrix for global and masked synthesis, with a rowwise Gram bound. -/
namespace XII.Frame
open Finset Filter Polynomial Arithmetic
open Arithmetic.Legendre
open scoped Classical Topology ComplexConjugate
noncomputable section

variable {S : Finset Node} {D n t d : ℕ} {V : ℝ} {a : ℕ → ℂ}

def read (n : ℕ) (u : ℕ → ℂ) (i : Box S) := colSum n i.val.2 u i.val.1

def synthesis (n : ℕ) (x : Box S → ℂ) (t : ℕ) :=
  ∑ j : Box S, conj (wave n 0 j.val.1 j.val.2 t) * x j

def weighted (n : ℕ) (S : Finset Node) (a : ℕ → ℂ) : Matrix (Box S) (Box S) ℂ :=
  fun i j => cross n i.val.2 j.val.2 i.val.1 j.val.1 a

def gram (n : ℕ) (S : Finset Node) := weighted n S (fun _ => 1)

theorem read_sub (n : ℕ) (u v : ℕ → ℂ) :
    read (S:=S) n (u-v) = read n u - read n v := by
  funext i
  simp only [read,colSum,Pi.sub_apply,sub_mul,sum_sub_distrib,sub_div]

theorem read_add (n : ℕ) (u v : ℕ → ℂ) :
    read (S:=S) n (u+v) = read n u + read n v := by
  funext i
  simp only [read,colSum,Pi.add_apply,add_mul,sum_add_distrib,add_div]

theorem read_scale (n : ℕ) (u : ℕ → ℂ) (c : ℂ) (i : Box S) :
    read n (fun t => c*u t) i = c * read n u i := by
  simp only [read,colSum,mul_assoc,← mul_sum,mul_div_assoc]

theorem synth_weighted (n : ℕ) (x : Box S → ℂ) (a : ℕ → ℂ) :
    read n (a * synthesis n x) = (weighted n S a).mulVec x := by
  funext i
  rw [read,colSum,Matrix.mulVec,dotProduct]
  simp only [weighted,cross,synthesis,Pi.mul_apply,mul_sum,sum_mul,div_mul_eq_mul_div,sum_div]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem read_synth (n : ℕ) (x : Box S → ℂ) :
    read n (synthesis n x) = (gram n S).mulVec x := by
  simpa only [Pi.mul_def,one_mul] using synth_weighted n x (fun _ => 1)

theorem Bounded.synth_bound (h : Bounded S D) (x : Box S → ℂ) (ht : t < n) :
    ‖synthesis n x t‖ ≤ (D:ℝ)^3 * (bound D * ‖x‖) := by
  have hb : 0 ≤ bound D := by unfold bound; positivity
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (bound D * ‖x‖) ?_).trans ?_)
  · intro j _
    rw [norm_mul,Complex.norm_conj]
    exact mul_le_mul (h.wave_le j ht) (norm_le_pi_norm x j) (norm_nonneg _) hb
  rw [card_univ,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right h.card_le (by positivity)

theorem conj_power {z : ℂ} (hz : z^d = 1) : (conj z)^d = 1 := by
  rw [← _root_.map_pow,hz,map_one]

theorem paired_power {z w : ℂ} (hz : z^d = 1) (hw : w^t = 1) : (z * conj w)^(d*t) = 1 := by
  rw [mul_pow,pow_mul,hz,one_pow,mul_comm d,pow_mul,conj_power hw,one_pow,one_mul]

theorem phase_one {z w : ℂ} (hu : ‖w‖ = 1) : z * conj w = 1 ↔ z = w := by
  have he : w * conj w = 1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hu]; norm_num
  have hn : conj w ≠ 0 := right_ne_zero_of_mul (he.trans_ne one_ne_zero)
  exact ⟨fun h => mul_right_cancel₀ hn (h.trans he.symm),by rintro rfl; exact he⟩

theorem Bounded.gram_error (h : Bounded S D) (hn : 0 < n) (i j : Box S) :
    ‖(gram n S - 1) i j‖ ≤ error n D := by
  obtain ⟨d,hd,hz⟩ := h.find _ i.property
  obtain ⟨e,he,hw⟩ := h.find _ j.property
  obtain ⟨hd0,hd1⟩ := mem_Icc.mp hd
  obtain ⟨he0,he1⟩ := mem_Icc.mp he
  have hh := Nat.mul_pos hd0 he0
  have hD := h.positive
  let μ : ℂ := if i.val.1 = j.val.1 then 1 else 0
  let q := i.val.1 * conj j.val.1
  have hpow : q^(d*e) = 1 := paired_power hz.pow_eq_one hw.pow_eq_one
  have hu : ‖q‖ = 1 := by unfold q; rw [norm_mul,Complex.norm_conj,h.modulus,
    h.modulus,one_mul]
  have hm : ‖μ‖ ≤ 1 := by unfold μ; split <;> simp
  have ha : ∑ x ∈ range (d*e), q^x = (↑(d*e:ℕ):ℂ)*μ := by
    have hq : q = 1 ↔ i.val.1 = j.val.1 := phase_one (h.modulus j)
    by_cases hz' : q = 1
    · simp [μ,hq.mp hz',hz']
    rw [cycle_geom hpow dvd_rfl hz',show μ=0 from if_neg (mt hq.mpr hz'),mul_zero]
  have ht := quadrature hn hh (cycles_pow hpow) (fun x => by rw [norm_pow,hu,one_pow])
    hm ha (h.degree _ i.property) (h.degree _ j.property)
  have heq : (if i.val.2=j.val.2 then μ else 0) = (if i=j then (1:ℂ) else 0) := by
    by_cases hi : i=j
    · subst j; simp [μ]
    rw [if_neg hi]
    unfold μ
    split_ifs with h1 h2
    · exact (hi (Subtype.ext (Prod.ext h2 h1))).elim
    all_goals rfl
  rw [heq] at ht
  simp only [Matrix.sub_apply,Matrix.one_apply,gram,weighted,cross_eq,one_mul]
  exact ht.trans (error_mono ((Nat.mul_le_mul hd1 he1).trans
    (by rw [← sq]; exact Nat.pow_le_pow_right hD (by decide)))
    (by exact_mod_cast hD) n)

end
end XII.Frame
