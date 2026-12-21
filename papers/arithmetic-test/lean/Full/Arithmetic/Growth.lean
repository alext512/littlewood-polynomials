import Arithmetic.Padded

/-! Upper and lower exponential bounds along an arbitrary sequence
of blocks. There is no uniformity requirement concealed in the notation. -/
namespace Arithmetic
open Filter
open scoped Topology
noncomputable section

def Below (M : ℕ → ℕ) (f : ℕ → ℝ) (a : ℝ) : Prop :=
  ∀ b : ℝ, a < b → ∀ᶠ i in atTop, f i ≤ sizeAt (M i) b

def Above (M : ℕ → ℕ) (f : ℕ → ℝ) (a : ℝ) : Prop :=
  ∀ b : ℝ, b < a → ∀ᶠ i in atTop, sizeAt (M i) b ≤ f i

structure Growth (M : ℕ → ℕ) (f : ℕ → ℝ) (a : ℝ) : Prop where
  nonneg : ∀ᶠ i in atTop, 0 ≤ f i
  bound : Below M f a

variable {m : ℕ} {a b c : ℝ} {M : ℕ → ℕ} {f g : ℕ → ℝ}

theorem sizeAt_add (m : ℕ) (a b : ℝ) :
    sizeAt m (a+b) = sizeAt m a * sizeAt m b := by
  rw [sizeAt,sizeAt,sizeAt,add_mul,Real.exp_add]

theorem sizeAt_one (m : ℕ) : sizeAt m 1 = block m := by rw [sizeAt_eq,Real.rpow_one]

theorem sizeAt_zero (m : ℕ) : sizeAt m 0 = 1 := by rw [sizeAt,zero_mul,Real.exp_zero]

theorem sizeAt_mono (m : ℕ) (h : a ≤ b) : sizeAt m a ≤ sizeAt m b :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h (Real.log_natCast_nonneg _))

theorem sizeAt_strict (hm : 0 < m) (h : a < b) : sizeAt m a < sizeAt m b :=
  Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right h (scale_pos hm))

theorem sizeAt_mul_block (m : ℕ) (a : ℝ) :
    sizeAt m a * (block m:ℝ) = sizeAt m (a+1) := by rw [sizeAt_add,sizeAt_one]

theorem sizeAt_const (c : ℝ) (ha : 0 < a) : ∀ᶠ m : ℕ in atTop, c ≤ sizeAt m a := by
  filter_upwards [poly_le_block_pow 1 ha, tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop c)] with m h h'
  rw [sizeAt_eq]
  rw [pow_one] at h
  exact h'.trans h

theorem growth_size (M : ℕ → ℕ) (a : ℝ) : Growth M (fun i => sizeAt (M i) a) a :=
  ⟨Eventually.of_forall fun _ => (sizeAt_pos _ _).le,fun _ h =>
    Eventually.of_forall fun i => sizeAt_mono (M i) h.le⟩

theorem above_size (M : ℕ → ℕ) (a : ℝ) : Above M (fun i => sizeAt (M i) a) a :=
  fun _ h => Eventually.of_forall fun i => sizeAt_mono (M i) h.le

theorem growth_const (hm : Tendsto M atTop atTop) (hc : 0 ≤ c) :
    Growth M (fun _ => c) 0 :=
  ⟨Eventually.of_forall fun _ => hc, fun _ h => hm.eventually (sizeAt_const _ h)⟩

theorem growth_poly (hm : Tendsto M atTop atTop) (d : ℕ) :
    Growth M (fun i => (M i : ℝ)^d) 0 := by
  refine ⟨Eventually.of_forall fun _ => by positivity,?_⟩
  intro b h
  filter_upwards [hm.eventually (poly_le_block_pow d h)] with i hi
  rwa [sizeAt_eq]

theorem Growth.enlarge (h : Growth M f a) (hh : a ≤ b) : Growth M f b :=
  ⟨h.nonneg,fun _ hb => h.bound _ (hh.trans_lt hb)⟩

theorem Growth.of_le (h : Growth M f a) (h₀ : ∀ᶠ i in atTop, 0 ≤ g i)
    (hle : ∀ᶠ i in atTop, g i ≤ f i) : Growth M g a := by
  refine ⟨h₀,?_⟩
  intro b h'
  filter_upwards [hle,h.bound _ h'] with i hi hi'
  exact hi.trans hi'

theorem Growth.mul (hf : Growth M f a) (hg : Growth M g b) :
    Growth M (fun i => f i * g i) (a+b) := by
  refine ⟨(hf.nonneg.and hg.nonneg).mono fun _ h => mul_nonneg h.1 h.2,?_⟩
  intro c h
  obtain ⟨d,h₁,h₂⟩ := exists_between (show a < c-b by linarith)
  filter_upwards [hf.bound d h₁,hg.bound (c-d) (by linarith),hg.nonneg] with i hi hj h0
  refine (mul_le_mul hi hj h0 (sizeAt_pos _ _).le).trans_eq ?_
  rw [← sizeAt_add,add_sub_cancel]

theorem Growth.const_mul (hf : Growth M f a) (hm : Tendsto M atTop atTop) (hc : 0 ≤ c) :
    Growth M (fun i => c * f i) a := by
  simpa only [zero_add] using (growth_const hm hc).mul hf

theorem Growth.polynomial (hf : Growth M f a) (hm : Tendsto M atTop atTop) (d : ℕ) :
    Growth M (fun i => (M i:ℝ)^d * f i) a := by
  simpa only [zero_add] using (growth_poly hm d).mul hf

theorem Growth.add (hf : Growth M f a) (hg : Growth M g a) (hm : Tendsto M atTop atTop) :
    Growth M (fun i => f i + g i) a := by
  refine ⟨(hf.nonneg.and hg.nonneg).mono fun _ h => add_nonneg h.1 h.2,?_⟩
  intro b h
  obtain ⟨c,hc,hb⟩ := exists_between h
  filter_upwards [hf.bound _ hc,hg.bound _ hc,hm.eventually (sizeAt_const 2 (sub_pos.mpr hb))]
    with i hi hj h2
  calc
    _ ≤ 2 * sizeAt (M i) c := by linarith
    _ ≤ sizeAt (M i) (b-c) * sizeAt (M i) c := mul_le_mul_of_nonneg_right h2 (sizeAt_pos _ _).le
    _ = _ := by rw [← sizeAt_add,sub_add_cancel]

theorem Growth.add_max (hf : Growth M f a) (hg : Growth M g b) (hm : Tendsto M atTop atTop) :
    Growth M (fun i => f i + g i) (max a b) :=
  (hf.enlarge (le_max_left _ _)).add (hg.enlarge (le_max_right _ _)) hm

theorem Growth.le (hf : Growth M f a) (hg : Above M g b) (hab : a < b) :
    ∀ᶠ i in atTop, f i ≤ g i := by
  obtain ⟨c,hc,hb⟩ := exists_between hab
  filter_upwards [hf.bound _ hc,hg _ hb] with i hi hj
  exact hi.trans hj

theorem Above.mul (hf : Above M f a) (hg : Above M g b) :
    Above M (fun i => f i * g i) (a+b) := by
  intro c h
  obtain ⟨d,h₁,h₂⟩ := exists_between (show c-b < a by linarith)
  filter_upwards [hf d h₂,hg (c-d) (by linarith)] with i hi hj
  refine le_trans ?_ (mul_le_mul hi hj (sizeAt_pos _ _).le ((sizeAt_pos _ _).le.trans hi))
  rw [← sizeAt_add,add_sub_cancel]

theorem Above.compare (hf : Above M f a) (hg : Growth M g b)
    (hm : Tendsto M atTop atTop) (h : ∀ᶠ i in atTop, f i ≤ g i) : a ≤ b := by
  by_contra! hh
  obtain ⟨c,hc,hc'⟩ := exists_between hh
  obtain ⟨d,hd,hd'⟩ := exists_between hc'
  obtain ⟨i,hfi,hgi,hi,hmi⟩ := ((hf d hd').and
    ((hg.bound _ hc).and (h.and (hm.eventually_gt_atTop 0)))).exists
  exact (not_le_of_gt (sizeAt_strict hmi hd)) ((hfi.trans hi).trans hgi)

end
end Arithmetic
